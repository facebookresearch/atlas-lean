/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.ShapleyTwoPlayer
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Transferable surplus, disagreement and the Nash product

Singleton coalition worths are measured in transferable units. The utilities used in a Nash
product may be quoted in different units, and a bargaining disagreement point need not match
the two standalone worths.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Example 12.4.1 and Definition 12.4.2, p. 210;
Definition 12.4.4 and Exercise 12.b, p. 211. The exercise asks to verify a stated payoff pair
for the unit-transfer case. The tradeoff, loss identity and core tests are derived here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SurplusBargaining

open ShapleyValue ShapleyTwoPlayer BondarevaShapleyWanted Set

/-- **Individually rational linear bargaining region.**
For utilities $x_0,x_1$ and disagreement utilities $d_0,d_1$, an agreement must weakly improve
each coordinate and use at most $s$ transferable units, with resource use $ax_0+bx_1$. The
tradeoff interpretation is for positive rates $a,b$; utility levels need not be positive.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 12.4.1 and the text after Definition 12.4.2, p. 210, give the region
at unit rates with strictly positive net surplus. The rate parameters are introduced here. -/
def agreements (a b s : ℝ) (d : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {x | d 0 ≤ x 0 ∧ d 1 ≤ x 1 ∧ a * x 0 + b * x 1 ≤ s}

/-- **Product of the two utility gains.**
For a real disagreement vector $d$ and agreement vector $x$, multiply the two individual
improvements $x_i-d_i$. In a bargaining maximization this function is compared only over the
specified individually rational region.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Definition 12.4.4 and (12.5), p. 211, give the product objective. -/
def product (d x : Fin 2 → ℝ) : ℝ := (x 0 - d 0) * (x 1 - d 1)

/-- **Maximizing agreements on a linear transfer budget.**
An optimizing utility vector belongs to the region with $x_i\ge d_i$ and $ax_0+bx_1\le s$,
and no other vector in that region has a larger product of gains over $d$. This set convention
allows no feasible agreement, or a singleton with zero gains; it does not impose the usual
bargaining axiom that a strictly improving agreement exists.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Definitions 12.4.2 and 12.4.4, pp. 210–211, require strict improvement to be
possible and maximize the Nash product. The set-valued extension at zero or negative surplus
and the linear budgets with non-unit rates are defined here. -/
def maximizing (a b s : ℝ) (d : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {x | x ∈ agreements a b s d ∧ ∀ y ∈ agreements a b s d, product d y ≤ product d x}

private abbrev surplus (a b s : ℝ) (d : Fin 2 → ℝ) := s - a * d 0 - b * d 1

-- At positive rates, for an individually rational feasible agreement, both summands on the
-- right are nonnegative; that sign observation is not part of `loss_identity`.
/-- **Nash-product loss from imbalance and unspent surplus.**
For any real rates $a,b$, budget $s$ and vectors $d,x$, write $D=s-ad_0-bd_1$ for net
available resources, $u=a(x_0-d_0)$ and $v=b(x_1-d_1)$ for resource gains. The difference
$D^2-4ab(x_0-d_0)(x_1-d_1)$ equals $(u-v)^2+(s-ax_0-bx_1)(D+u+v)$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 12.b, p. 211, asks to check the stipulated Nash and Shapley point of
Example 12.4.1. This loss decomposition for arbitrary linear tradeoffs is proved here. -/
theorem loss_identity (a b s : ℝ) (d x : Fin 2 → ℝ) :
    let D := s - a * d 0 - b * d 1
    let u := a * (x 0 - d 0); let v := b * (x 1 - d 1)
    D ^ 2 - 4 * a * b * product d x = (u - v) ^ 2 + (s - a * x 0 - b * x 1) * (D + u + v) := by
  dsimp [product]; ring

private theorem half_bound {u v D : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v ≤ D) :
    4 * u * v ≤ D ^ 2 ∧ (4 * u * v = D ^ 2 → u = D / 2 ∧ v = D / 2) := by
  have hn := add_nonneg hu hv; have hD := hn.trans hs
  have hsq := (sq_le_sq₀ hn hD).mpr hs
  refine ⟨by nlinarith only [hsq, sq_nonneg (u - v)], fun eq => ?_⟩
  have zero : (u - v) ^ 2 = 0 := by nlinarith only [eq, hsq, sq_nonneg (u - v)]
  have h := sub_eq_zero.mp (sq_eq_zero_iff.mp zero)
  have hh := (sq_eq_sq₀ hn hD).mp (by nlinarith only [eq, zero] : (u + v) ^ 2 = D ^ 2)
  exact ⟨by linarith, by linarith⟩

/-- **Exact feasibility and all Nash-product maximizers at positive exchange rates.**
For real disagreement utilities $d_0,d_1$, real budget $s$ and strictly positive rates $a,b$,
set $D=s-ad_0-bd_1$. A feasible agreement exists exactly when $D\ge0$. In that case the only
maximizer has utilities $d_0+D/(2a),d_1+D/(2b)$; each receives half the surplus in resource
units, not necessarily equal utility gains. At $D=0$ this is just disagreement. For $D<0$
there is no maximizing agreement. Free disposal is allowed; budget exhaustion is a conclusion.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 12.4.1, p. 210, assumes positive surplus at unit rates; Exercise
12.b, p. 211, gives the proposed unit-rate solution for verification. The arbitrary-rate
maximization and the feasibility boundary, including both degenerate cases, are proved here. -/
theorem maximizing_iff (a b s : ℝ) (ha : 0 < a) (hb : 0 < b) (d : Fin 2 → ℝ) :
    let D := s - a * d 0 - b * d 1
    ((agreements a b s d).Nonempty ↔ 0 ≤ D) ∧ ∀ x : Fin 2 → ℝ,
      x ∈ maximizing a b s d ↔ 0 ≤ D ∧ x 0 = d 0 + D / (2 * a) ∧ x 1 = d 1 + D / (2 * b) := by
  let D := surplus a b s d
  have feas (x : Fin 2 → ℝ) (hx : x ∈ agreements a b s d) : 0 ≤ D := by
    rcases hx with ⟨h, k, c⟩; dsimp [D, surplus]; nlinarith only [c,
      mul_nonneg ha.le (sub_nonneg.mpr h), mul_nonneg hb.le (sub_nonneg.mpr k)]
  refine ⟨⟨fun ⟨x, h⟩ => feas x h, fun h => ⟨d, le_rfl, le_rfl, by linarith⟩⟩, fun x => ?_⟩
  let z : Fin 2 → ℝ := ![d 0 + D / (2 * a), d 1 + D / (2 * b)]
  have z₀ : a * (z 0 - d 0) = D / 2 := by change a * (d 0 + D / (2 * a) - d 0) = _; field_simp; ring
  have z₁ : b * (z 1 - d 1) = D / 2 := by change b * (d 1 + D / (2 * b) - d 1) = _; field_simp; ring
  have pos : 0 < 4 * a * b := by positivity
  have mulprod (y : Fin 2 → ℝ) :
      4 * a * b * product d y = 4 * (a * (y 0 - d 0)) * (b * (y 1 - d 1)) := by
    unfold product; ring
  have hit : 4 * a * b * product d z = D ^ 2 := by rw [mulprod, z₀, z₁]; ring
  have inz (h : 0 ≤ D) : z ∈ agreements a b s d := by
    refine ⟨le_add_of_nonneg_right (by positivity), le_add_of_nonneg_right (by positivity), ?_⟩
    dsimp [D, surplus] at z₀ z₁; linarith only [z₀, z₁]
  have cmp (y : Fin 2 → ℝ) (hy : y ∈ agreements a b s d) :=
    half_bound (mul_nonneg ha.le (sub_nonneg.mpr hy.1)) (mul_nonneg hb.le (sub_nonneg.mpr hy.2.1))
      (show a * (y 0 - d 0) + b * (y 1 - d 1) ≤ D by dsimp [D, surplus]; linarith only [hy.2.2])
  constructor
  · rintro ⟨hx, opt⟩; have hd := feas x hx
    have ge := mul_le_mul_of_nonneg_left (opt z (inz hd)) pos.le
    rw [hit, mulprod] at ge
    have eq := le_antisymm (cmp x hx).1 ge
    obtain ⟨l, r⟩ := (cmp x hx).2 eq
    refine ⟨hd, ?_, ?_⟩
    · have := (eq_div_iff ha.ne').mpr (by linarith only [l] : (x 0 - d 0) * a = D / 2)
      convert congrArg (d 0 + ·) this using 1 <;> ring
    · have := (eq_div_iff hb.ne').mpr (by linarith only [r] : (x 1 - d 1) * b = D / 2)
      convert congrArg (d 1 + ·) this using 1 <;> ring
  · rintro ⟨hd, l, r⟩
    have he : x = z := by funext i; fin_cases i <;> assumption
    subst x; refine ⟨inz hd, fun y hy => (mul_le_mul_iff_right₀ pos).mp ?_⟩
    rw [hit, mulprod]; exact (cmp y hy).1

/-- **Two-person cooperative game in transferable units.**
The empty coalition is worth zero, the two singleton coalitions have specified real worths
$w_0,w_1$, and the grand coalition has real worth $s$. No sign, monotonicity or superadditivity
hypothesis is built into this encoding.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 12.b, p. 211, asks for a Shapley-value comparison using the
bargaining data of Example 12.4.1, p. 210. The explicit characteristic function used for
that comparison and its unrestricted real parameters are specified here. -/
noncomputable def pairGame (w : Fin 2 → ℝ) (s : ℝ) : CoopGame (Fin 2) where
  charFun T := by
    classical exact if 0 ∈ T then (if 1 ∈ T then s else w 0) else if 1 ∈ T then w 1 else 0
  empty := by simp

private theorem grand (w : Fin 2 → ℝ) (s : ℝ) : (pairGame w s).charFun Set.univ = s := by
  simp [pairGame]
private theorem single (w : Fin 2 → ℝ) (s : ℝ) (i : Fin 2) : (pairGame w s).charFun {i} = w i := by
  fin_cases i <;> norm_num [pairGame]

private theorem phi (w : Fin 2 → ℝ) (s : ℝ) (i : Fin 2) :
    shapleyFormula (pairGame w s) i = w i + (s - w 0 - w 1) / 2 := by
  rw [shapleyFormula_fin_two, grand, single, single, single]

private theorem core_iff (w : Fin 2 → ℝ) (s : ℝ) (y : Fin 2 → ℝ) :
    IsCoreAllocation (pairGame w s) y ↔ y 0 + y 1 = s ∧ w 0 ≤ y 0 ∧ w 1 ≤ y 1 := by
  have small : ∀ T : Finset (Fin 2), T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = Finset.univ := by decide
  constructor
  · rintro ⟨he, hc⟩; rw [Fin.sum_univ_two, grand] at he
    exact ⟨he, by simpa only [Finset.coe_singleton, single, Finset.sum_singleton] using hc {0},
      by simpa only [Finset.coe_singleton, single, Finset.sum_singleton] using hc {1}⟩
  · rintro ⟨he, l, r⟩; refine ⟨by simpa only [Fin.sum_univ_two, grand] using he, ?_⟩
    intro T; rcases small T with h | h | h | h <;> subst T
    · simp [pairGame]
    · simpa only [Finset.coe_singleton, single, Finset.sum_singleton] using l
    · simpa only [Finset.coe_singleton, single, Finset.sum_singleton] using r
    · simp only [Finset.coe_univ, Fin.sum_univ_two, grand, he, le_rfl]

/-- **When the bargaining point agrees with the Shapley allocation or lies in the core.**
Fix a two-player cooperative game with real standalone worths $w_0,w_1$ and grand worth $s$ in
transferable units. Independently choose disagreement utilities $d_0,d_1$ and positive resource
rates $a,b$. Suppose $x$ maximizes the Nash product under $ax_0+bx_1\le s$ and $x_i\ge d_i$.
Compare the resource allocation $y=(ax_0,bx_1)$, not raw utilities, with cooperative payoffs.
Put $h=ad_0-bd_1-(w_0-w_1)$. Then $y$ is the Shapley allocation exactly when $h=0$. It is in
the core exactly when $|h|\le s-w_0-w_1$. Thus coincidence and coalitional feasibility have
different tests, and the latter is impossible for a game with negative cooperative surplus.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 12.b, p. 211, asks to verify coincidence for the unit-transfer
example with matching disagreement and standalone data. The equivalences for separately chosen
outside options and non-unit conversion rates, including the exact core test, are proved here. -/
theorem resource_comparison (a b s : ℝ) (ha : 0 < a) (hb : 0 < b) (d w x : Fin 2 → ℝ)
    (hx : x ∈ maximizing a b s d) :
    let y : Fin 2 → ℝ := ![a * x 0, b * x 1]
    let h := a * d 0 - b * d 1 - (w 0 - w 1)
    (y = shapleyFormula (pairGame w s) ↔ h = 0) ∧
      (IsCoreAllocation (pairGame w s) y ↔ |h| ≤ s - w 0 - w 1) := by
  obtain ⟨_, l, r⟩ := ((maximizing_iff a b s ha hb d).2 x).mp hx
  have y₀ : 2 * (a * x 0) = s + a * d 0 - b * d 1 := by rw [l]; field_simp; ring
  have y₁ : 2 * (b * x 1) = s + b * d 1 - a * d 0 := by rw [r]; field_simp; ring
  dsimp only; constructor
  · constructor
    · intro he; have z := congrFun he 0; rw [phi] at z; change a * x 0 = _ at z; linarith
    · intro he; funext i; rw [phi]; fin_cases i
      · change a * x 0 = w 0 + (s - w 0 - w 1) / 2; linarith
      · change b * x 1 = w 1 + (s - w 0 - w 1) / 2; linarith
  · rw [core_iff, abs_le]; change (a * x 0 + b * x 1 = s ∧ w 0 ≤ a * x 0 ∧ w 1 ≤ b * x 1) ↔ _
    constructor
    · rintro ⟨_, zl, zr⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨zl, zr⟩; exact ⟨by linarith, by linarith, by linarith⟩

/-- **Coincidence in the transferable two-person bargaining problem.**
For real standalone worths $d_0,d_1$ and grand worth $s\ge d_0+d_1$, use the standalones as
disagreement utilities and common units for both players. With $x_0+x_1\le s$ and $x_i\ge d_i$,
the set of Nash-product maximizers is exactly the singleton containing the cooperative game's
Shapley allocation. Its coordinates are $(s+d_0-d_1)/2$ and $(s+d_1-d_0)/2$ and it belongs to
the core. Equality of $s$ and the disagreement sum gives the degenerate point $d$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 12.b, p. 211, displays the proposed common allocation and asks to
verify it for Example 12.4.1, p. 210, with positive net surplus. The verification, core
membership and extension to zero surplus are proved here. -/
theorem unit_transfer (s : ℝ) (d : Fin 2 → ℝ) (hs : d 0 + d 1 ≤ s) :
    maximizing 1 1 s d = {shapleyFormula (pairGame d s)} ∧
    shapleyFormula (pairGame d s) = ![(s + d 0 - d 1) / 2, (s + d 1 - d 0) / 2] ∧
    IsCoreAllocation (pairGame d s) (shapleyFormula (pairGame d s)) := by
  have form (i : Fin 2) := phi d s i
  refine ⟨?_, ?_, ?_⟩
  · ext x; rw [(maximizing_iff 1 1 s zero_lt_one zero_lt_one d).2, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, l, r⟩; funext i; rw [form]; fin_cases i
      · simpa using l
      · simpa using r
    · rintro rfl; simp only [form, one_mul, mul_one, and_self, and_true]; linarith
  · funext i; rw [form]; fin_cases i <;> simp <;> ring
  · rw [core_iff, form, form]; exact ⟨by ring, by linarith, by linarith⟩

/-- **Price implementing the equal-surplus agreement.**
Measure payments in millions. A seller values the house at one and a buyer at $1+s$. The
utility from agreement at price $p$ is $p-1$ for the seller and $1+s-p$ for the buyer. Suppose
outside utilities $d_0,d_1$ are nonnegative and $d_0+d_1\le s$. A price in $[1,1+s]$ implements
the maximum-product utility pair exactly when $p=1+(s+d_0-d_1)/2$. Both the price interval and
individual rationality constrain the implementation.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 12.4.1, p. 210, gives the values and alternatives and asks for a
price. Its agreement-payoff sentence reverses the role labels relative to the stated values.
Here the seller receives the price and the buyer pays it. The implementing price is derived
from those valuations and the utility allocation posed in Exercise 12.b, p. 211. -/
theorem price_iff (s d₀ d₁ p : ℝ) (h₀ : 0 ≤ d₀) (h₁ : 0 ≤ d₁) (hs : d₀ + d₁ ≤ s) :
    (p ∈ Icc 1 (1 + s) ∧ (![p - 1, 1 + s - p] : Fin 2 → ℝ) ∈ maximizing 1 1 s ![d₀, d₁]) ↔
      p = 1 + (s + d₀ - d₁) / 2 := by
  rw [(maximizing_iff 1 1 s zero_lt_one zero_lt_one ![d₀, d₁]).2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one, Set.mem_Icc]
  constructor
  · rintro ⟨_, _, h, _⟩; linarith
  · intro h; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩

end MathlibExt.GameTheory.SurplusBargaining
