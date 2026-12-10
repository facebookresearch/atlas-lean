/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-person Nash bargaining

The feasible set consists of payoff pairs, not allocations. Following Karlin and Peres, every
feasible pair is individually rational; the disagreement point need not itself be feasible.
-/

@[expose] public section

namespace MathlibExt.GameTheory.NashBargaining

open Set Filter Topology

/-- **Two-person bargaining problem.** The feasible payoffs form a compact convex subset $S$ of
$\mathbb R^2$. Every feasible payoff is at least the disagreement payoff $d$ in both coordinates,
and some feasible payoff is strictly greater in both. The disagreement payoff need not be in $S$.

Source: A. R. Karlin and Y. Peres, [*Game Theory,
Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors’ version of
December 13, 2016, Definition 12.4.2. -/
structure Problem where
  feasible : Set (ℝ × ℝ)
  disagreement : ℝ × ℝ
  compact : IsCompact feasible
  convex : Convex ℝ feasible
  lower : ∀ x ∈ feasible, disagreement ≤ x
  improvable : ∃ x ∈ feasible, disagreement.1 < x.1 ∧ disagreement.2 < x.2

-- Gain product relative to the disagreement point.
def Problem.product (P : Problem) (x : ℝ × ℝ) : ℝ :=
  (x.1 - P.disagreement.1) * (x.2 - P.disagreement.2)

-- Extreme value theorem for the continuous gain product.
private theorem exists_max (P : Problem) : ∃ x ∈ P.feasible, IsMaxOn P.product P.feasible x := by
  obtain ⟨w, hw, _⟩ := P.improvable
  exact P.compact.exists_isMaxOn ⟨w, hw⟩ (by unfold Problem.product; fun_prop)

private theorem gains_pos (P : Problem) {a : ℝ × ℝ} (ha : a ∈ P.feasible)
    (hm : IsMaxOn P.product P.feasible a) :
    0 < a.1 - P.disagreement.1 ∧ 0 < a.2 - P.disagreement.2 := by
  obtain ⟨w, hw, hw₁, hw₂⟩ := P.improvable
  have hpos : 0 < P.product a :=
    (mul_pos (sub_pos.mpr hw₁) (sub_pos.mpr hw₂)).trans_le (hm hw)
  exact (mul_pos_iff.mp hpos).resolve_right (fun h => (not_lt_of_ge
    (sub_nonneg.mpr (P.lower a ha).1)) h.1)

-- Differentiate along the feasible segment from a maximizer to another feasible point, by
-- dividing the quadratic increment by the positive step size and taking its limit at zero.
private theorem support (P : Problem) {a x : ℝ × ℝ} (ha : a ∈ P.feasible)
    (hm : IsMaxOn P.product P.feasible a) (hx : x ∈ P.feasible) :
    (x.1 - a.1) * (a.2 - P.disagreement.2) + (x.2 - a.2) * (a.1 - P.disagreement.1) ≤ 0 := by
  let L := (x.1 - a.1) * (a.2 - P.disagreement.2) + (x.2 - a.2) * (a.1 - P.disagreement.1)
  let Q := (x.1 - a.1) * (x.2 - a.2)
  have step (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) : L + t * Q ≤ 0 := by
    have h := hm (P.convex ha hx (sub_nonneg.mpr ht₁) ht.le (sub_add_cancel 1 t))
    change (((1 - t) * a.1 + t * x.1) - _) * (((1 - t) * a.2 + t * x.2) - _) ≤ _ at h
    apply nonpos_of_mul_nonpos_right _ ht
    dsimp [L, Q, Problem.product] at *
    nlinarith only [h]
  have hlim : Tendsto (fun t : ℝ => L + t * Q) (𝓝[>] 0) (𝓝 L) := by
    have hcont : Continuous (fun t : ℝ => L + t * Q) := by fun_prop
    have hh : Tendsto (fun t : ℝ => L + t * Q) (𝓝[>] 0) (𝓝 (L + 0 * Q)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul, add_zero] using hh
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
    with t ht ht₁ using step t ht ht₁.le

private theorem max_unique (P : Problem) {a x : ℝ × ℝ} (ha : a ∈ P.feasible)
    (hm : IsMaxOn P.product P.feasible a) (hx : x ∈ P.feasible) (he : P.product x = P.product a) :
    x = a := by
  obtain ⟨hA, hB⟩ := gains_pos P ha hm
  let A := a.1 - P.disagreement.1
  let B := a.2 - P.disagreement.2
  let X := x.1 - P.disagreement.1
  let Y := x.2 - P.disagreement.2
  change X * Y = A * B at he
  have hX : 0 ≤ X := sub_nonneg.mpr (P.lower x hx).1
  have hlin : X * B + Y * A ≤ 2 * A * B := by
    dsimp [X, Y, A, B]
    nlinarith only [support P ha hm hx]
  have hsq : B * (X - A) ^ 2 ≤ 0 := by
    nlinarith only [mul_le_mul_of_nonneg_right hlin hX, congrArg (· * A) he]
  have hXA : X = A := by
    have := nonpos_of_mul_nonpos_right hsq hB
    nlinarith [sq_nonneg (X - A)]
  rw [hXA] at he
  have hYB : Y = B := mul_left_cancel₀ (show A ≠ 0 from ne_of_gt hA) he
  exact Prod.ext (sub_left_inj.mp hXA) (sub_left_inj.mp hYB)

/-- **Bargaining solution rule.** A rule chooses a feasible utility pair for every two-person
bargaining problem.

Source: A. R. Karlin and Y. Peres, [*Game Theory,
Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors’ version of
December 13, 2016, Definition 12.4.3. -/
abbrev Rule := (P : Problem) → P.feasible

/-- **Nash bargaining solution.** Select the feasible payoff pair maximizing the product of the
two players' gains over their disagreement payoffs.

Source: A. R. Karlin and Y. Peres, [*Game Theory,
Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors’ version of
December 13, 2016, Definition 12.4.4. -/
@[no_expose] noncomputable def nash : Rule := fun P => ⟨_, (exists_max P).choose_spec.1⟩

private theorem nash_max (P : Problem) : IsMaxOn P.product P.feasible (nash P).1 :=
  (exists_max P).choose_spec.2

-- Positive rescalings and translations are applied separately to the two utilities.
def rescale (u v x : ℝ × ℝ) : ℝ × ℝ := (u.1 * x.1 + v.1, u.2 * x.2 + v.2)

def Problem.transform (P : Problem) (u v : ℝ × ℝ) (hu : 0 < u.1 ∧ 0 < u.2) : Problem where
  feasible := rescale u v '' P.feasible
  disagreement := rescale u v P.disagreement
  compact := P.compact.image (by unfold rescale; fun_prop)
  convex := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, P.convex hx hy ha hb hab, ?_⟩
    ext <;> simp [rescale] <;> nlinarith [congrArg (· * v.1) hab, congrArg (· * v.2) hab]
  lower := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨add_le_add_left (mul_le_mul_of_nonneg_left (P.lower x hx).1 hu.1.le) _,
      add_le_add_left (mul_le_mul_of_nonneg_left (P.lower x hx).2 hu.2.le) _⟩
  improvable := by
    obtain ⟨x, hx, h₁, h₂⟩ := P.improvable
    exact ⟨rescale u v x, ⟨x, hx, rfl⟩, add_lt_add_left (mul_lt_mul_of_pos_left h₁ hu.1) _,
      add_lt_add_left (mul_lt_mul_of_pos_left h₂ hu.2) _⟩

/-- **Nash bargaining axioms.** A bargaining rule commutes with independent positive affine
changes of utility. No feasible point dominates its choice in both coordinates with at least
one strict improvement. If disagreement payoffs coincide and the feasible set is invariant
under swapping players, the chosen payoffs coincide. Finally, restricting the feasible set
without changing disagreement leaves the choice unchanged if the old choice is still feasible.

Source: A. R. Karlin and Y. Peres, [*Game Theory,
Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors’ version of
December 13, 2016, §12.4, axioms between Definitions 12.4.3 and 12.4.4. -/
structure Axioms (F : Rule) : Prop where
  covariance : ∀ P u v hu, (F (P.transform u v hu)).1 = rescale u v (F P).1
  pareto : ∀ P y, y ∈ P.feasible → (F P).1 ≤ y → (F P).1 = y
  symmetry : ∀ P, P.disagreement.1 = P.disagreement.2 →
    (∀ x ∈ P.feasible, x.swap ∈ P.feasible) → (F P).1.1 = (F P).1.2
  independence : ∀ P Q, P.disagreement = Q.disagreement → P.feasible ⊆ Q.feasible →
    (F Q).1 ∈ P.feasible → (F P).1 = (F Q).1

/-- **The Nash product singles out one agreement.** In a two-person bargaining problem, a
feasible utility pair maximizes the product of the two gains over disagreement if and only if
it is the Nash bargaining solution. The feasible set is compact and convex, every feasible pair
is individually rational, and some pair improves strictly on both disagreement utilities.

Source: A. R. Karlin and Y. Peres, [*Game Theory,
Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors’ version of
December 13, 2016, Definition 12.4.4 and Remark 12.4.5. -/
theorem isMaxOn_product_iff (P : Problem) {x : ℝ × ℝ} (hx : x ∈ P.feasible) :
    IsMaxOn P.product P.feasible x ↔ x = (nash P).1 := by
  refine ⟨fun hm => max_unique P (nash P).2 (nash_max P) hx ?_, ?_⟩
  · exact (nash_max P hx).antisymm (hm (nash P).2)
  · rintro rfl
    exact nash_max P

private theorem nash_axioms : Axioms nash where
  covariance P u v hu := by
    symm
    let Q := P.transform u v hu
    have scale (x : ℝ × ℝ) : Q.product (rescale u v x) = u.1 * u.2 * P.product x := by
      dsimp [Q, Problem.transform, Problem.product, rescale]; ring
    apply (isMaxOn_product_iff Q ⟨_, (nash P).2, rfl⟩).mp
    rintro _ ⟨x, hx, rfl⟩
    change Q.product (rescale u v x) ≤ Q.product (rescale u v (nash P).1)
    rw [scale, scale]
    exact mul_le_mul_of_nonneg_left (nash_max P hx) (mul_pos hu.1 hu.2).le
  pareto P y hy hle := by
    obtain ⟨h₁, h₂⟩ := gains_pos P (nash P).2 (nash_max P)
    apply (max_unique P (nash P).2 (nash_max P) hy _).symm
    exact (nash_max P hy).antisymm <| mul_le_mul (sub_le_sub_right hle.1 _)
      (sub_le_sub_right hle.2 _) h₂.le (sub_nonneg.mpr (P.lower _ hy).1)
  symmetry P hd hs := by
    have he := max_unique P (nash P).2 (nash_max P) (hs _ (nash P).2) (by
      simp [Problem.product, hd, mul_comm])
    exact congrArg Prod.snd he
  independence P Q hd hs hx := by
    symm
    apply (isMaxOn_product_iff P hx).mp
    intro y hy
    simpa only [Problem.product, hd] using nash_max Q (hs hy)

-- The symmetric comparison problem used after normalization.
private def triangle : Problem where
  feasible := {x | (0 : ℝ × ℝ) ≤ x ∧ x.1 + x.2 ≤ 2}
  disagreement := 0
  compact := by
    apply (isCompact_Icc (a := (0 : ℝ × ℝ)) (b := (2, 2))).of_isClosed_subset
    · exact isClosed_Ici.inter (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
    · intro x ⟨hx, hs⟩
      have h₁ : 0 ≤ x.1 := hx.1
      have h₂ : 0 ≤ x.2 := hx.2
      exact ⟨hx, by constructor <;> dsimp <;> linarith⟩
  convex := by
    intro x hx y hy a b ha hb hab
    obtain ⟨hx₀, hx₂⟩ := hx
    obtain ⟨hy₀, hy₂⟩ := hy
    refine ⟨⟨add_nonneg (mul_nonneg ha hx₀.1) (mul_nonneg hb hy₀.1),
      add_nonneg (mul_nonneg ha hx₀.2) (mul_nonneg hb hy₀.2)⟩, ?_⟩
    change a * x.1 + b * y.1 + (a * x.2 + b * y.2) ≤ 2
    nlinarith only [mul_le_mul_of_nonneg_left hx₂ ha, mul_le_mul_of_nonneg_left hy₂ hb, hab]
  lower _ hx := hx.1
  improvable := ⟨(1, 1), by norm_num [Prod.le_def], by norm_num, by norm_num⟩

private theorem triangle_choice {F : Rule} (hf : Axioms F) : (F triangle).1 = (1, 1) := by
  have hs := hf.symmetry triangle rfl (fun x ⟨hx, hs⟩ =>
    ⟨⟨hx.2, hx.1⟩, by simpa only [Prod.fst_swap, Prod.snd_swap, add_comm] using hs⟩)
  have hsum := (F triangle).2.2
  have hle : (F triangle).1 ≤ ((1, 1) : ℝ × ℝ) := by
    constructor <;> dsimp <;> linarith
  exact hf.pareto triangle _ (by norm_num [triangle, Prod.le_def]) hle

private theorem normalized_choice {F : Rule} (hf : Axioms F) (P : Problem)
    (hd : P.disagreement = 0) (ha : (nash P).1 = (1, 1)) : (F P).1 = (1, 1) := by
  have hh := triangle_choice hf
  have sub : P.feasible ⊆ triangle.feasible := by
    intro x hx
    have h := support P (nash P).2 (nash_max P) hx
    rw [ha, hd] at h
    exact ⟨hd ▸ P.lower x hx, by dsimp at h; linarith⟩
  have hone : (F triangle).1 ∈ P.feasible := by rw [hh, ← ha]; exact (nash P).2
  exact (hf.independence P triangle hd sub hone).trans hh

/-- **Nash's characterization of two-person bargaining.** The rule selecting the feasible
utility pair with maximal product of gains over disagreement satisfies positive affine covariance,
Pareto optimality, symmetry and independence of irrelevant alternatives. Every feasible selection
rule satisfying all four axioms is this rule. The feasible sets are compact and convex, are
coordinatewise above disagreement, and admit a strict joint improvement.

Source: A. R. Karlin and Y. Peres, [*Game Theory,
Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors’ version of
December 13, 2016, Theorem 12.4.6. -/
theorem nash_unique : Axioms nash ∧ ∀ F, Axioms F → F = nash := by
  refine ⟨nash_axioms, fun F hf => funext fun P => Subtype.ext ?_⟩
  let a := (nash P).1
  let d := P.disagreement
  let u : ℝ × ℝ := ((a.1 - d.1)⁻¹, (a.2 - d.2)⁻¹)
  let v : ℝ × ℝ := (-(u.1 * d.1), -(u.2 * d.2))
  have hg := gains_pos P (nash P).2 (nash_max P)
  have hu : 0 < u.1 ∧ 0 < u.2 := ⟨inv_pos.mpr hg.1, inv_pos.mpr hg.2⟩
  let Q := P.transform u v hu
  have hd : Q.disagreement = 0 := by ext <;> simp [Q, Problem.transform, rescale, v, d]
  have hn : (nash Q).1 = (1, 1) := by
    rw [nash_axioms.covariance P u v hu]
    change (u.1 * a.1 + -(u.1 * d.1), u.2 * a.2 + -(u.2 * d.2)) = (1, 1)
    apply Prod.ext <;> dsimp only <;> rw [← sub_eq_add_neg, ← mul_sub]
    · exact inv_mul_cancel₀ hg.1.ne'
    · exact inv_mul_cancel₀ hg.2.ne'
  have he : rescale u v (F P).1 = rescale u v (nash P).1 :=
    (hf.covariance P u v hu).symm.trans <| (normalized_choice hf Q hd hn).trans <|
      hn.symm.trans (nash_axioms.covariance P u v hu)
  exact Prod.ext (mul_left_cancel₀ hu.1.ne' (add_right_cancel (congrArg Prod.fst he)))
    (mul_left_cancel₀ hu.2.ne' (add_right_cancel (congrArg Prod.snd he)))

end MathlibExt.GameTheory.NashBargaining
