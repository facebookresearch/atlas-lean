/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Topology.Compactness.Compact

/-! # Affiliated auctions and linear incentive contracts

The Milgrom–Weber linkage principle and revenue ranking, and the Holmström–Milgrom theorem on
linear contracts under Brownian moral hazard.
-/

@[expose] public section

namespace WantedExt.Economics.AffiliatedAuctionsLinkageWanted

/-! ## The symmetric affiliated-signals model -/

/-- **Symmetric affiliated-signals model** with `k + 1` bidders. Hidden variables `S` and bidder
signals `X i` on a probability space; the value to bidder `i` is `u(S, X i, (X j)_{j ≠ i})` with
`u` symmetric in the other signals, nonnegative, continuous, nondecreasing and integrable. The
joint law of `(S, X)` has a density `f` that is symmetric in the signals, affiliated
(`f (z ⊔ z') f (z ⊓ z') ≥ f z f z'`), and positive and continuous exactly on a product of
intervals. Source: P. R. Milgrom and R. J. Weber, Econometrica 50 (1982),
https://doi.org/10.2307/1911865. -/
structure AffiliatedModel (Ω : Type*) [MeasurableSpace Ω] (m k : ℕ) where
  /-- The probability measure. -/
  P : MeasureTheory.Measure Ω
  isProb : MeasureTheory.IsProbabilityMeasure P
  /-- The hidden variables. -/
  S : Ω → Fin m → ℝ
  /-- The bidders' signals. -/
  X : Fin (k + 1) → Ω → ℝ
  /-- The common value function. -/
  u : (Fin m → ℝ) → ℝ → (Fin k → ℝ) → ℝ
  u_symm : ∀ (σ : Equiv.Perm (Fin k)) s x y, u s x (y ∘ σ) = u s x y
  u_nonneg : ∀ s x y, 0 ≤ u s x y
  u_cont : Continuous (fun q : (Fin m → ℝ) × ℝ × (Fin k → ℝ) => u q.1 q.2.1 q.2.2)
  u_mono : Monotone (fun q : (Fin m → ℝ) × ℝ × (Fin k → ℝ) => u q.1 q.2.1 q.2.2)
  integrable_value : ∀ i, MeasureTheory.Integrable
    (fun ω => u (S ω) (X i ω) (fun j => X (i.succAbove j) ω)) P
  /-- The joint density of `(S, X)`. -/
  f : (Fin m ⊕ Fin (k + 1) → ℝ) → ℝ
  measurable_joint : Measurable (fun ω => Sum.elim (S ω) (fun i => X i ω))
  law_eq : P.map (fun ω => Sum.elim (S ω) (fun i => X i ω)) =
    MeasureTheory.volume.withDensity (fun z => ENNReal.ofReal (f z))
  affiliated : ∀ z z', f z * f z' ≤ f (z ⊔ z') * f (z ⊓ z')
  symmetric : ∀ (σ : Equiv.Perm (Fin (k + 1))) z, f (fun j => z (Sum.map id σ j)) = f z
  support_box : ∃ lo hi : Fin m ⊕ Fin (k + 1) → ℝ, (∀ j, lo j < hi j) ∧
    (∀ z, 0 < f z ↔ ∀ j, z j ∈ Set.Icc (lo j) (hi j)) ∧
    ContinuousOn f {z | ∀ j, z j ∈ Set.Icc (lo j) (hi j)}

/-- **Seller's signal** `X0` for the model `M`: the joint law of `(S, X0, X)` has a density `g`
that is symmetric in the bidder signals, affiliated, and positive and continuous exactly on a
product of intervals. Source: Milgrom–Weber (1982), https://doi.org/10.2307/1911865. -/
structure SellerSignal {Ω : Type*} [MeasurableSpace Ω] {m k : ℕ}
    (M : AffiliatedModel Ω m k) where
  /-- The seller's signal. -/
  X0 : Ω → ℝ
  /-- The joint density of `(S, X0, X)`. -/
  g : (Fin m ⊕ Option (Fin (k + 1)) → ℝ) → ℝ
  measurable_joint : Measurable
    (fun ω => Sum.elim (M.S ω) (fun o => Option.elim o (X0 ω) (fun i => M.X i ω)))
  law_eq : M.P.map
      (fun ω => Sum.elim (M.S ω) (fun o => Option.elim o (X0 ω) (fun i => M.X i ω))) =
    MeasureTheory.volume.withDensity (fun z => ENNReal.ofReal (g z))
  affiliated : ∀ z z', g z * g z' ≤ g (z ⊔ z') * g (z ⊓ z')
  symmetric : ∀ (σ : Equiv.Perm (Fin (k + 1))) z,
    g (fun j => z (Sum.map id (Option.map σ) j)) = g z
  support_box : ∃ lo hi : Fin m ⊕ Option (Fin (k + 1)) → ℝ, (∀ j, lo j < hi j) ∧
    (∀ z, 0 < g z ↔ ∀ j, z j ∈ Set.Icc (lo j) (hi j)) ∧
    ContinuousOn g {z | ∀ j, z j ∈ Set.Icc (lo j) (hi j)}

namespace AffiliatedModel

variable {Ω : Type*} [MeasurableSpace Ω] {m k : ℕ}

/-- **Value to bidder `i`**, `Vᵢ = u(S, Xᵢ, (Xⱼ)_{j ≠ i})`. Source: Milgrom–Weber (1982),
https://doi.org/10.2307/1911865. -/
noncomputable def value (M : AffiliatedModel Ω m k) (i : Fin (k + 1)) (ω : Ω) : ℝ :=
  M.u (M.S ω) (M.X i ω) (fun j => M.X (i.succAbove j) ω)

/-- **Highest rival signal** `Y₁ = max_{j ≠ 0} Xⱼ` of bidder `0`. Source: Milgrom–Weber (1982),
https://doi.org/10.2307/1911865. -/
noncomputable def maxRival (M : AffiliatedModel Ω m k) (ω : Ω) : ℝ :=
  ⨆ j : {j : Fin (k + 1) // j ≠ 0}, M.X j ω

/-- **`v(x, y) = E[V₁ | X₁ = x, Y₁ = y]`**, characterized on rectangles:
`E[V₁; X₁ ∈ (a, b], Y₁ ∈ (c, d]] = E[v(X₁, Y₁); X₁ ∈ (a, b], Y₁ ∈ (c, d]]`. Source:
Milgrom–Weber (1982), https://doi.org/10.2307/1911865. -/
def IsConditionalValue (M : AffiliatedModel Ω m k) (v : ℝ → ℝ → ℝ) : Prop :=
  ∀ a b c d : ℝ, MeasureTheory.integral
      (M.P.restrict {ω | M.X 0 ω ∈ Set.Ioc a b ∧ M.maxRival ω ∈ Set.Ioc c d}) (M.value 0) =
    MeasureTheory.integral
      (M.P.restrict {ω | M.X 0 ω ∈ Set.Ioc a b ∧ M.maxRival ω ∈ Set.Ioc c d})
      (fun ω => v (M.X 0 ω) (M.maxRival ω))

end AffiliatedModel

/-- **Bidding strategy** `s n x r D`: the planned exit (or bid) of a bidder with signal `x`
after the public announcement `r`, once `n` rivals have dropped out at the prices `D` (newest
first). Sealed-bid and Dutch formats use `s 0 x r []`. Source: Milgrom–Weber (1982),
https://doi.org/10.2307/1911865. -/
abbrev Strategy : Type := ℕ → ℝ → ℝ → List ℝ → ℝ

/-- **Auction formats.** Source: Milgrom–Weber (1982), https://doi.org/10.2307/1911865. -/
inductive Format
  /-- The first-price sealed-bid auction. -/
  | firstPrice
  /-- The Dutch auction: the price falls until a bidder stops it, so the bidder with the highest
  stopping price `s 0 x r []` wins and pays that price. -/
  | dutch
  /-- The second-price sealed-bid auction. -/
  | secondPrice
  /-- The English (button) auction. -/
  | english

open Classical in
/-- **One English-auction exit**: among the active bidders, one with the lowest planned exit
price (at least the last exit price) drops out at that price. Source: Milgrom–Weber (1982),
https://doi.org/10.2307/1911865. -/
noncomputable def englishStep {k : ℕ} (plan : Fin (k + 1) → ℕ → List ℝ → ℝ) :
    Finset (Fin (k + 1)) × List ℝ → Finset (Fin (k + 1)) × List ℝ := fun st =>
  if h : st.1.Nonempty then
    (st.1.erase (Classical.epsilon (fun j => j ∈ st.1 ∧ max (plan j st.2.length st.2)
        (st.2.headD 0) = st.1.inf' h (fun l => max (plan l st.2.length st.2) (st.2.headD 0)))),
      st.1.inf' h (fun l => max (plan l st.2.length st.2) (st.2.headD 0)) :: st.2)
  else st

open Classical in
/-- **Allocation and payment** of bidder `i` in a format, given the profile, the signals `x`
and the announcement `r`. Sealed bids and Dutch stopping prices split ties equally; the first
price and the Dutch auction charge the winner's own bid or stopping price, the second price the
highest rival bid; the English auction runs `k` exits and charges the last exit price to the
remaining bidder. Source: Milgrom–Weber (1982), https://doi.org/10.2307/1911865. -/
noncomputable def outcome {k : ℕ} (F : Format) (s : Fin (k + 1) → Strategy)
    (x : Fin (k + 1) → ℝ) (r : ℝ) (i : Fin (k + 1)) : ℝ × ℝ :=
  match F with
  | .english =>
    let fin := (englishStep (fun j n D => s j n (x j) r D))^[k] (Finset.univ, [])
    if i ∈ fin.1 then (1, fin.2.headD 0) else (0, 0)
  | .firstPrice =>
    let w := Finset.univ.filter (fun j => ∀ l, s l 0 (x l) r [] ≤ s j 0 (x j) r [])
    if i ∈ w then (1 / w.card, s i 0 (x i) r [] / w.card) else (0, 0)
  | .dutch =>
    let w := Finset.univ.filter (fun j => ∀ l, s l 0 (x l) r [] ≤ s j 0 (x j) r [])
    if i ∈ w then (1 / w.card, s i 0 (x i) r [] / w.card) else (0, 0)
  | .secondPrice =>
    let w := Finset.univ.filter (fun j => ∀ l, s l 0 (x l) r [] ≤ s j 0 (x j) r [])
    if i ∈ w then (1 / w.card, (⨆ j : {j // j ≠ i}, s j 0 (x j) r []) / w.card) else (0, 0)

namespace AffiliatedModel

variable {Ω : Type*} [MeasurableSpace Ω] {m k : ℕ}

/-- **Expected payoff** of bidder `i` when the public announcement is the random variable `r`.
Source: Milgrom–Weber (1982), https://doi.org/10.2307/1911865. -/
noncomputable def expectedPayoff (M : AffiliatedModel Ω m k) (F : Format) (r : Ω → ℝ)
    (s : Fin (k + 1) → Strategy) (i : Fin (k + 1)) : ℝ :=
  MeasureTheory.integral M.P (fun ω =>
    (outcome F s (fun j => M.X j ω) (r ω) i).1 * M.value i ω -
      (outcome F s (fun j => M.X j ω) (r ω) i).2)

/-- **Expected selling price** (expected revenue). Source: Milgrom–Weber (1982),
https://doi.org/10.2307/1911865. -/
noncomputable def expectedPrice (M : AffiliatedModel Ω m k) (F : Format) (r : Ω → ℝ)
    (s : Fin (k + 1) → Strategy) : ℝ :=
  MeasureTheory.integral M.P (fun ω => ∑ i, (outcome F s (fun j => M.X j ω) (r ω) i).2)

/-- **Regular profile**: measurable strategies whose payoffs and price are integrable. Source:
Milgrom–Weber (1982), https://doi.org/10.2307/1911865. -/
def IsRegularProfile (M : AffiliatedModel Ω m k) (F : Format) (r : Ω → ℝ)
    (s : Fin (k + 1) → Strategy) : Prop :=
  (∀ j n D, Measurable (fun q : ℝ × ℝ => s j n q.1 q.2 D)) ∧
    (∀ i, MeasureTheory.Integrable (fun ω =>
      (outcome F s (fun j => M.X j ω) (r ω) i).1 * M.value i ω -
        (outcome F s (fun j => M.X j ω) (r ω) i).2) M.P) ∧
    MeasureTheory.Integrable (fun ω => ∑ i, (outcome F s (fun j => M.X j ω) (r ω) i).2) M.P

/-- **Symmetric equilibrium in nondecreasing strategies**: every bidder uses `b`, `b` is
nondecreasing in the signal, the profile is regular, and no bidder gains by any regular
unilateral deviation. Source: Milgrom–Weber (1982), https://doi.org/10.2307/1911865. -/
def IsSymmetricEquilibrium (M : AffiliatedModel Ω m k) (F : Format) (r : Ω → ℝ)
    (b : Strategy) : Prop :=
  (∀ n r' D, Monotone (fun x => b n x r' D)) ∧ M.IsRegularProfile F r (fun _ => b) ∧
    ∀ i (b' : Strategy), M.IsRegularProfile F r (Function.update (fun _ => b) i b') →
      M.expectedPayoff F r (Function.update (fun _ => b) i b') i ≤
        M.expectedPayoff F r (fun _ => b) i

end AffiliatedModel

open AffiliatedModel in
/-- **Milgrom–Weber linkage principle and revenue ranking.** Let `n = k + 1 ≥ 2`, let the
bidders' signals lie almost surely in `[xlo, xhi]`, and let `v(x, y) = E[V₁ | X₁ = x, Y₁ = y]`
be continuous and strictly increasing in `x` on `[xlo, xhi]²`. (1) The first-price,
second-price and English auctions have symmetric equilibria in nondecreasing strategies, and
the second-price auction has one bidding `b(x) = v(x, x)` on `[xlo, xhi]`. (2) For suitable
such equilibria the expected price of the English auction is at least that of the second-price
auction, which is at least that of the first-price auction; the Dutch auction has the same
allocation and payments as the first-price auction for every profile, hence the same
equilibria and expected price. (3) For a seller's signal `X0` affiliated with `(S, X)`, in
each format publicly announcing `X0` does not lower the expected price, and full revelation
yields an expected price at least that of any equilibrium under any measurable revelation
policy `φ(X0)`. Source: P. R. Milgrom and R. J. Weber, *A Theory of Auctions and Competitive
Bidding*, Econometrica 50 (1982), 1089–1122, https://doi.org/10.2307/1911865. -/
public theorem_wanted milgrom_weber_linkage_principle {Ω : Type*} [MeasurableSpace Ω]
    (m k : ℕ) (M : AffiliatedModel Ω m k) (v : ℝ → ℝ → ℝ) (xlo xhi : ℝ) :
    1 ≤ k → xlo < xhi → (∀ i, ∀ᶠ ω in MeasureTheory.ae M.P, M.X i ω ∈ Set.Icc xlo xhi) →
    (∀ i, ∀ x ∈ Set.Icc xlo xhi, ∀ ε : ℝ, 0 < ε → 0 < M.P {ω | |M.X i ω - x| < ε}) →
    M.IsConditionalValue v →
    ContinuousOn (Function.uncurry v) (Set.Icc xlo xhi ×ˢ Set.Icc xlo xhi) →
    (∀ y ∈ Set.Icc xlo xhi, StrictMonoOn (fun x => v x y) (Set.Icc xlo xhi)) →
    ((∃ b, M.IsSymmetricEquilibrium Format.firstPrice (fun _ => 0) b) ∧
      (∃ b, M.IsSymmetricEquilibrium Format.secondPrice (fun _ => 0) b ∧
        ∀ x ∈ Set.Icc xlo xhi, ∀ r, b 0 x r [] = v x x) ∧
      ∃ b, M.IsSymmetricEquilibrium Format.english (fun _ => 0) b) ∧
    (∃ bF bS bE, M.IsSymmetricEquilibrium Format.firstPrice (fun _ => 0) bF ∧
      M.IsSymmetricEquilibrium Format.secondPrice (fun _ => 0) bS ∧
      (∀ x ∈ Set.Icc xlo xhi, ∀ r, bS 0 x r [] = v x x) ∧
      M.IsSymmetricEquilibrium Format.english (fun _ => 0) bE ∧
      M.expectedPrice Format.firstPrice (fun _ => 0) (fun _ => bF) ≤
        M.expectedPrice Format.secondPrice (fun _ => 0) (fun _ => bS) ∧
      M.expectedPrice Format.secondPrice (fun _ => 0) (fun _ => bS) ≤
        M.expectedPrice Format.english (fun _ => 0) (fun _ => bE)) ∧
    (∀ (s : Fin (k + 1) → Strategy) (x : Fin (k + 1) → ℝ) (r : ℝ) (i : Fin (k + 1)),
      outcome Format.dutch s x r i = outcome Format.firstPrice s x r i) ∧
    ∀ (sig : SellerSignal M) (F : Format),
      (∃ b0 b1, M.IsSymmetricEquilibrium F (fun _ => 0) b0 ∧
        M.IsSymmetricEquilibrium F sig.X0 b1 ∧
        M.expectedPrice F (fun _ => 0) (fun _ => b0) ≤ M.expectedPrice F sig.X0 (fun _ => b1)) ∧
      ∃ b1, M.IsSymmetricEquilibrium F sig.X0 b1 ∧ ∀ (φ : ℝ → ℝ) (b : Strategy), Measurable φ →
        M.IsSymmetricEquilibrium F (fun ω => φ (sig.X0 ω)) b →
          M.expectedPrice F (fun ω => φ (sig.X0 ω)) (fun _ => b) ≤
            M.expectedPrice F sig.X0 (fun _ => b1)

/-! ## Linear contracts under Brownian moral hazard -/

/-- **Standard `d`-dimensional Brownian motion** with respect to `filt` under `P`: adapted,
continuous paths from `0`, and for `s ≤ t`, every `E ∈ filt s` and `u ∈ ℝᵈ`,
`E[1_E cos(u · (W_t - W_s))] = P(E) exp(-|u|² (t - s) / 2)` and the sine moment vanishes, i.e.
increments are independent of the past and Gaussian `N(0, (t - s) I)`. Source: B. Holmström
and P. Milgrom, Econometrica 55 (1987), https://doi.org/10.2307/1913238. -/
def IsStandardBrownian {Ω : Type*} [m0 : MeasurableSpace Ω] {d : ℕ}
    (filt : MeasureTheory.Filtration ℝ m0) (P : MeasureTheory.Measure Ω)
    (W : ℝ → Ω → Fin d → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) 1, @Measurable Ω (Fin d → ℝ) (filt t) _ (W t)) ∧
    (∀ ω, W 0 ω = 0) ∧ (∀ ω, ContinuousOn (fun t => W t ω) (Set.Icc 0 1)) ∧
    ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → ∀ (u : Fin d → ℝ) (E : Set Ω),
      @MeasurableSet Ω (filt s) E →
      MeasureTheory.integral (P.restrict E)
          (fun ω => Real.cos (∑ j, u j * (W t ω j - W s ω j))) =
        (P E).toReal * Real.exp (-((∑ j, u j ^ 2) * (t - s)) / 2) ∧
      MeasureTheory.integral (P.restrict E)
          (fun ω => Real.sin (∑ j, u j * (W t ω j - W s ω j))) = 0

/-- Progressive measurability on `[0, 1]` with respect to `filt`: for every `t ∈ [0, 1]`,
`(s, ω) ↦ X s ω` is `ℬ([0, t]) ⊗ filt t`-measurable on `[0, t] × Ω`. -/
def ProgMeasurable {Ω β : Type*} [m0 : MeasurableSpace Ω] [MeasurableSpace β]
    (filt : MeasureTheory.Filtration ℝ m0) (X : ℝ → Ω → β) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    @Measurable (Set.Icc (0 : ℝ) t × Ω) β (@Prod.instMeasurableSpace _ _ _ (filt t)) _
      (fun p => X p.1.1 p.2)

/-- **Brownian agency model** (weak formulation). The observed account process `X` on `[0, 1]`
generates the filtration `filt` (`filt t = σ(X s : 0 ≤ s ≤ t)`); each admissible drift `μ`
(progressively measurable, with
values in the compact
convex set `A` with nonempty interior) induces a probability law `law μ` under which
`X_t = ∫₀ᵗ μ_s ds + Σ W_t` for a standard Brownian motion `W` and a nonsingular matrix `Σ`. The
flow cost `c` is strictly convex and `C¹`; the agent has CARA coefficient `r > 0` over the wage
net of total effort cost and reservation wage `wbar`; the principal values `benefit · X₁ - w`
with CARA coefficient `R ≥ 0` (`R = 0`: risk neutral). Source: B. Holmström and P. Milgrom,
Econometrica 55 (1987), https://doi.org/10.2307/1913238. -/
structure BrownianAgencyModel (Ω : Type*) [m0 : MeasurableSpace Ω] (d : ℕ) where
  /-- The observation filtration. -/
  filt : MeasureTheory.Filtration ℝ m0
  /-- The account process. -/
  X : ℝ → Ω → Fin d → ℝ
  X_zero : ∀ ω, X 0 ω = 0
  X_adapted : MeasureTheory.Adapted filt X
  filt_eq : ∀ t, filt t = ⨆ (s : ℝ) (_ : 0 ≤ s ∧ s ≤ t), MeasurableSpace.comap (X s) inferInstance
  /-- The volatility matrix. -/
  Sig : Matrix (Fin d) (Fin d) ℝ
  Sig_det : Sig.det ≠ 0
  /-- The drift set. -/
  A : Set (Fin d → ℝ)
  A_compact : IsCompact A
  A_convex : Convex ℝ A
  A_interior : (interior A).Nonempty
  /-- The flow cost of effort. -/
  c : (Fin d → ℝ) → ℝ
  c_strictConvex : StrictConvexOn ℝ A c
  c_contDiff : ContDiff ℝ 1 c
  /-- The agent's absolute risk aversion. -/
  r : ℝ
  r_pos : 0 < r
  /-- The reservation wage. -/
  wbar : ℝ
  /-- The principal's absolute risk aversion (`0`: risk neutral). -/
  R : ℝ
  R_nonneg : 0 ≤ R
  /-- The principal's value of the terminal accounts. -/
  benefit : Fin d → ℝ
  /-- The law of output paths induced by a drift process. -/
  law : (ℝ → Ω → Fin d → ℝ) → MeasureTheory.Measure Ω
  law_spec : ∀ μ : ℝ → Ω → Fin d → ℝ, ProgMeasurable filt μ →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ω, μ t ω ∈ A) →
    MeasureTheory.IsProbabilityMeasure (law μ) ∧ ∃ W, IsStandardBrownian filt (law μ) W ∧
      ∀ᶠ ω in MeasureTheory.ae (law μ), ∀ t ∈ Set.Icc (0 : ℝ) 1, X t ω =
        intervalIntegral (fun s => μ s ω) 0 t MeasureTheory.volume + Sig.mulVec (W t ω)

namespace BrownianAgencyModel

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- **Admissible drift**: progressively measurable for the observations and `A`-valued. Source:
Holmström–Milgrom
(1987), https://doi.org/10.2307/1913238. -/
def IsAdmissibleDrift (M : BrownianAgencyModel Ω d) (μ : ℝ → Ω → Fin d → ℝ) : Prop :=
  ProgMeasurable M.filt μ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ω, μ t ω ∈ M.A

/-- **Agent's expected utility** `E_μ[-exp(-r (w - ∫₀¹ c(μ_t) dt))]`. Source:
Holmström–Milgrom (1987), https://doi.org/10.2307/1913238. -/
noncomputable def agentUtility (M : BrownianAgencyModel Ω d) (w : Ω → ℝ)
    (μ : ℝ → Ω → Fin d → ℝ) : ℝ :=
  MeasureTheory.integral (M.law μ) (fun ω =>
    -Real.exp (-(M.r * (w ω - intervalIntegral (fun t => M.c (μ t ω)) 0 1
      MeasureTheory.volume))))

open Classical in
/-- **Principal's expected utility** of `benefit · X₁ - w`: linear if `R = 0`, CARA
`-exp(-R y)` otherwise. Source: Holmström–Milgrom (1987), https://doi.org/10.2307/1913238. -/
noncomputable def principalUtility (M : BrownianAgencyModel Ω d) (w : Ω → ℝ)
    (μ : ℝ → Ω → Fin d → ℝ) : ℝ :=
  MeasureTheory.integral (M.law μ) (fun ω =>
    if M.R = 0 then ∑ j, M.benefit j * M.X 1 ω j - w ω
    else -Real.exp (-(M.R * (∑ j, M.benefit j * M.X 1 ω j - w ω))))

/-- **Total effort cost** `∫₀¹ c(μ_t) dt` along a path. Source: Holmström–Milgrom (1987),
https://doi.org/10.2307/1913238. -/
noncomputable def effortCost (M : BrownianAgencyModel Ω d) (μ : ℝ → Ω → Fin d → ℝ) (ω : Ω) :
    ℝ :=
  intervalIntegral (fun t => M.c (μ t ω)) 0 1 MeasureTheory.volume

open Classical in
/-- **Implementable contract**: the wage is a measurable function of the path on `[0, 1]`, the
agent's exponential utility and the principal's utility are integrable, the drift is optimal
among admissible drifts with integrable utility, and the agent accepts. Source:
Holmström–Milgrom (1987), https://doi.org/10.2307/1913238. -/
def IsImplementable (M : BrownianAgencyModel Ω d) (w : Ω → ℝ) (μ : ℝ → Ω → Fin d → ℝ) :
    Prop :=
  @MeasureTheory.StronglyMeasurable Ω ℝ _ (M.filt 1) w ∧ M.IsAdmissibleDrift μ ∧
    MeasureTheory.Integrable (fun ω => Real.exp (-(M.r * (w ω - M.effortCost μ ω))))
      (M.law μ) ∧
    MeasureTheory.Integrable (fun ω => if M.R = 0 then ∑ j, M.benefit j * M.X 1 ω j - w ω
      else -Real.exp (-(M.R * (∑ j, M.benefit j * M.X 1 ω j - w ω)))) (M.law μ) ∧
    (∀ μ', M.IsAdmissibleDrift μ' →
      MeasureTheory.Integrable (fun ω => Real.exp (-(M.r * (w ω - M.effortCost μ' ω))))
        (M.law μ') →
      M.agentUtility w μ' ≤ M.agentUtility w μ) ∧
    -Real.exp (-(M.r * M.wbar)) ≤ M.agentUtility w μ

/-- **Optimal contract**: implementable and maximizing the principal's expected utility among
implementable pairs. Source: Holmström–Milgrom (1987), https://doi.org/10.2307/1913238. -/
def IsOptimalContract (M : BrownianAgencyModel Ω d) (w : Ω → ℝ) (μ : ℝ → Ω → Fin d → ℝ) :
    Prop :=
  M.IsImplementable w μ ∧ ∀ w' μ', M.IsImplementable w' μ' →
    M.principalUtility w' μ' ≤ M.principalUtility w μ

end BrownianAgencyModel

open BrownianAgencyModel in
/-- **Holmström–Milgrom linear contracts under Brownian moral hazard.** (1) In every
`d`-dimensional Brownian agency model the principal's problem has an optimal contract whose
wage `α + β · X₁` is affine in the terminal accounts and whose drift is constant. (2) In one
dimension with a principal valuing `X₁` (CARA coefficient `R ≥ 0`, `R = 0` risk neutral) and
volatility `σ = Σ₀₀`, an optimal affine contract with constant interior drift `μ` has `μ`
maximizing the static normal surplus `m - c(m) - (σ² / 2) (r c'(m)² + R (1 - c'(m))²)` over
`A` and slope `β = c'(μ)`. Source: B. Holmström and
P. Milgrom, *Aggregation and Linearity in the Provision of Intertemporal Incentives*,
Econometrica 55 (1987), 303–328, https://doi.org/10.2307/1913238. -/
public theorem_wanted holmstrom_milgrom_linear_contracts (Ω : Type*) [MeasurableSpace Ω] :
    (∀ (d : ℕ) (M : BrownianAgencyModel Ω d), ∃ (α : ℝ) (β : Fin d → ℝ) (m : Fin d → ℝ),
      m ∈ M.A ∧ M.IsOptimalContract (fun ω => α + ∑ j, β j * M.X 1 ω j) (fun _ _ => m)) ∧
    ∀ (M : BrownianAgencyModel Ω 1) (α β : ℝ) (m : ℝ), M.benefit = (fun _ => 1) →
      (fun _ => m) ∈ interior M.A →
      M.IsOptimalContract (fun ω => α + β * M.X 1 ω 0) (fun _ _ => fun _ => m) →
      (∀ m' : ℝ, (fun _ => m') ∈ M.A →
        m' - M.c (fun _ => m') - M.Sig 0 0 ^ 2 / 2 *
            (M.r * deriv (fun t => M.c (fun _ => t)) m' ^ 2 +
              M.R * (1 - deriv (fun t => M.c (fun _ => t)) m') ^ 2) ≤
          m - M.c (fun _ => m) - M.Sig 0 0 ^ 2 / 2 *
            (M.r * deriv (fun t => M.c (fun _ => t)) m ^ 2 +
              M.R * (1 - deriv (fun t => M.c (fun _ => t)) m) ^ 2)) ∧
      β = deriv (fun t => M.c (fun _ => t)) m

end WantedExt.Economics.AffiliatedAuctionsLinkageWanted
