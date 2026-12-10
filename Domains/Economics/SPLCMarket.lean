/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Consumer.ExpenditureDuality
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Fisher and Arrow–Debreu markets with separable piecewise-linear concave utilities

A market has finitely many divisible goods `j : G`, each in total supply `1`, and finitely many
agents `i : B`. Agent `i`'s utility for a bundle `x : G → ℝ` is additively separable,
`uᵢ(x) = ∑ⱼ fᵢⱼ(xⱼ)`, where each `fᵢⱼ` is a nonnegative, nondecreasing, concave, piecewise-linear
function of the amount of good `j` (a `PLCUtility`), given by its *segments*: finitely many
pieces with rational slopes and rational lengths, followed by an unbounded last piece with a
rational slope. In a *Fisher market* agent `i` has a rational budget `e(i) ≥ 0`; in an
*Arrow–Debreu market* she has a rational endowment `w(i) ≥ 0` of goods, each good's endowments
summing to its supply `1`, and at prices `p` her budget is the value `p ⬝ᵥ w(i)` of her
endowment. Prices `p ≥ 0` are *equilibrium prices* if every agent can be given a utility-maximizing
affordable bundle so that every good is allocated in full.

## Main definitions

* `PLCUtility`: a nonnegative, nondecreasing, concave, piecewise-linear function given by segments.
* `SPLCMarket`: a Fisher or Arrow–Debreu market with separable piecewise-linear concave utilities.
* `SPLCMarket.IsEquilibriumPrices`: equilibrium prices.
* `SPLCMarket.size`: the number of bits of the market's rational data.

## Implementation notes

The value `PLCUtility.eval f x` is defined for every real `x` and is `0` for `x ≤ 0`; only its
values for `x ≥ 0` are used. A market records its agents' means as a sum: `Sum.inl e` for the
budgets `e` of a Fisher market and `Sum.inr w` for the endowments `w` of an Arrow–Debreu market.
Affordable bundles and utility-maximizing bundles are those of
`Economics.Consumer.IsMarshallianDemand`, with the consumption set of nonnegative bundles, as for
`LinearFisherMarket.IsEquilibrium`. Equilibrium prices are any `p ≥ 0`, as on the wiki page,
where the source takes the price equilibria of an Arrow–Debreu market in the unit simplex and
their positive multiples. So for an Arrow–Debreu market `p = 0` is equilibrium prices exactly
when every agent can be given a utility-maximizing bundle at zero prices with every good
allocated in full, which happens when all utilities are bounded and satiated within the
supplies. `ExchangeEconomy.IsWalrasianEquilibrium` is not used: it allows excess supply of goods
priced at zero and asks for `p ≠ 0`, where these equilibrium prices allocate every good in
full. A rational `q` is written with `1 + ⌈log₂(|num q| + 1)⌉`
bits for its sign and numerator and `⌈log₂(den q + 1)⌉` bits for its denominator, the size of an
integer being the one of `LinearProgram.encodingSizes`.

## References

* V. V. Vazirani and M. Yannakakis, *Market equilibrium under separable, piecewise-linear,
  concave utilities*, Journal of the ACM 58(3), Article 10 (2011), Section 2 (the Fisher model),
  Section 5 and Section 6 (the Arrow–Debreu model); read in the authors' posted copy of the
  published version.
-/

@[expose] public section

namespace MathlibExt.Economics

open Matrix

/-- **Piecewise-linear concave utility function.** A function `f` of the amount of a good, given
by its *segments*: finitely many bounded segments, starting at `0`, with rational slopes `cₖ` and
rational lengths `ℓₖ > 0`, followed by an unbounded last segment with rational slope `c`. The
slopes do not increase from one segment to the next, the last one included, and `c ≥ 0`. For
`x ≥ 0`, `f(x) = ∑ₖ cₖ * min (max (x - aₖ) 0) ℓₖ + c * max (x - a) 0`, where `aₖ` is the total
length of the segments before the `k`-th and `a` the total length of the bounded segments. So `f`
is nonnegative, nondecreasing, concave and piecewise linear, with `f(0) = 0`.

Source: Vazirani and Yannakakis (Journal of the ACM 58, 2011; read in the authors' posted copy of
the published version), Section 2, which describes the functions by their segments, each with a
rational slope and a rational amount, and Section 6, where the last segment of a function is
infinite. -/
structure PLCUtility where
  /-- The bounded segments, in order from `0`, each given by its slope and its length. -/
  segments : List (ℚ × ℚ)
  /-- The slope of the last, unbounded segment. -/
  lastSlope : ℚ
  /-- Every bounded segment has positive length. -/
  length_pos : ∀ s ∈ segments, 0 < s.2
  /-- The slopes do not increase from one segment to the next, the last segment included. -/
  slope_antitone : (segments.map Prod.fst ++ [lastSlope]).Pairwise (· ≥ ·)
  /-- The slope of the last segment is nonnegative. -/
  lastSlope_nonneg : 0 ≤ lastSlope

namespace PLCUtility

-- The value at `x` of the function with the segments `l` followed by a last segment of slope `c`.
noncomputable def evalSegments (c : ℚ) : List (ℚ × ℚ) → ℝ → ℝ
  | [], x => c * max x 0
  | s :: l, x => s.1 * min (max x 0) s.2 + evalSegments c l (x - s.2)

-- The value `f(x)` of the function `f`.
noncomputable def eval (f : PLCUtility) (x : ℝ) : ℝ :=
  evalSegments f.lastSlope f.segments x

-- The number of bits of a rational: a sign bit, the bits of the numerator's absolute value and
-- those of the denominator.
def ratSize (q : ℚ) : ℕ :=
  1 + q.num.natAbs.size + q.den.size

-- The number of bits of the slopes and lengths of all the segments of `f`.
def size (f : PLCUtility) : ℕ :=
  (f.segments.map fun s => ratSize s.1 + ratSize s.2).sum + ratSize f.lastSlope

end PLCUtility

/-- **Market with separable piecewise-linear concave utilities.** A market with a finite set `G`
of divisible goods, each in total supply `1`, and a finite set `B` of agents. Agent `i` has, for
each good `j`, a piecewise-linear concave utility function `fᵢⱼ` (`PLCUtility`), and her utility
for a bundle `x : G → ℝ`, `x ≥ 0`, is `uᵢ(x) = ∑ⱼ fᵢⱼ(xⱼ)`. The market is either
* a *Fisher market* (`means = Sum.inl e`): agent `i` has a budget `e(i) ∈ ℚ`, `e(i) ≥ 0`, and at
  prices `p` she can afford the bundles `x ≥ 0` with `p ⬝ᵥ x ≤ e(i)`; or
* an *Arrow–Debreu market* (`means = Sum.inr w`): agent `i` has an endowment
  `w(i) = (w i j)ⱼ ≥ 0` with rational entries, with `∑ᵢ w i j = 1` for every good `j`, and at prices
  `p` she can afford the bundles `x ≥ 0` with `p ⬝ᵥ x ≤ p ⬝ᵥ w(i)`.

Source: Vazirani and Yannakakis (Journal of the ACM 58, 2011; read in the authors' posted copy of
the published version), Section 2 (the Fisher model) and Sections 5 and 6 (the Arrow–Debreu
model). -/
structure SPLCMarket (B G : Type*) [Fintype B] where
  /-- `utility i j` is agent `i`'s utility function `fᵢⱼ` for good `j`. -/
  utility : B → G → PLCUtility
  /-- The agents' budgets (a Fisher market) or endowments (an Arrow–Debreu market). -/
  means : (B → ℚ) ⊕ (B → G → ℚ)
  /-- Budgets are nonnegative; endowments are nonnegative and sum to `1` for every good. -/
  means_valid : match means with
    | Sum.inl e => ∀ i, 0 ≤ e i
    | Sum.inr w => (∀ i j, 0 ≤ w i j) ∧ ∀ j, ∑ i, w i j = 1

namespace SPLCMarket

variable {B G : Type*} [Fintype B] [Fintype G] (M : SPLCMarket B G)

-- Agent `i`'s utility `uᵢ(x) = ∑ⱼ fᵢⱼ(xⱼ)` for the bundle `x`.
noncomputable def utilityOf (i : B) (x : G → ℝ) : ℝ :=
  ∑ j, (M.utility i j).eval (x j)

-- Agent `i`'s budget at prices `p`: her budget in a Fisher market, the value `p ⬝ᵥ w(i)` of her
-- endowment in an Arrow–Debreu market.
noncomputable def budget (p : G → ℝ) (i : B) : ℝ :=
  match M.means with
  | Sum.inl e => e i
  | Sum.inr w => p ⬝ᵥ fun j => (w i j : ℝ)

/-- **Equilibrium prices.** In a market `M` with separable piecewise-linear concave utilities,
prices `p : G → ℝ` are equilibrium prices if `p ≥ 0` and there is an allocation `x`, giving agent
`i` the bundle `x i`, such that every bundle `x i` maximizes agent `i`'s utility over the bundles
`y ≥ 0` she can afford at `p` (`p ⬝ᵥ y ≤ e(i)` in a Fisher market, `p ⬝ᵥ y ≤ p ⬝ᵥ w(i)` in an
Arrow–Debreu market), `x i` itself being such a bundle, and every good is allocated in full:
`∑ᵢ x i j = 1` for every good `j`.

Source: introduced here, for the market-clearing prices of a Fisher market of Vazirani and
Yannakakis (Journal of the ACM 58, 2011; read in the authors' posted copy of the published
version), Section 2, and their price equilibria of an Arrow–Debreu market, Section 6, which are
taken there in the unit simplex `{p ≥ 0 | ∑ⱼ p j = 1}`, Section 5 adding their positive
multiples. -/
def IsEquilibriumPrices (p : G → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ ∃ x : B → G → ℝ,
    (∀ i, _root_.Economics.Consumer.IsMarshallianDemand (M.utilityOf i) {z | 0 ≤ z} p
      (M.budget p i) (x i)) ∧
    ∀ j, ∑ i, x i j = 1

/-- **Size of a market.** The number of bits needed to write the rational data of a market `M`
with separable piecewise-linear concave utilities: the slopes and lengths of all segments of all
its utility functions, and its budgets or endowments. A rational `q` takes
`1 + ⌈log₂(|num q| + 1)⌉ + ⌈log₂(den q + 1)⌉` bits, for its sign, its numerator and its
denominator in lowest terms.

Source: introduced here, for the input of Vazirani and Yannakakis (Journal of the ACM 58, 2011;
read in the authors' posted copy of the published version), Section 6, whose input numbers are
rationals with at most `b` bits in numerator and denominator: the endowments and the slopes and
lengths of all segments. -/
def size : ℕ :=
  (∑ i, ∑ j, (M.utility i j).size) +
    match M.means with
    | Sum.inl e => ∑ i, PLCUtility.ratSize (e i)
    | Sum.inr w => ∑ i, ∑ j, PLCUtility.ratSize (w i j)

end SPLCMarket

end MathlibExt.Economics
