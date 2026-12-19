/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.MatrixMultiplicationExponent
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A real tensor of rank three and border rank two -/

public section
namespace Cslib.Complexity.Algebraic
open MatrixMultiplicationExponent

/-- **The unnormalized real W-tensor.** In the standard basis $(e_1,e_2)$ this is
$e_2\otimes e_1\otimes e_1+e_1\otimes e_2\otimes e_1+e_1\otimes e_1\otimes e_2$.
Its three nonzero coefficients are all one.

Source: V. de Silva and L.-H. Lim, *Tensor rank and the ill-posedness of the best low-rank
approximation problem*, read in [arXiv:math/0607647v2](https://arxiv.org/pdf/math/0607647v2),
§4.2, (4.4) and the standard-basis slices (4.6), p. 17. -/
@[expose] def wTensor (i j k : Fin 2) : ℝ := if i.val + j.val + k.val = 1 then 1 else 0

namespace WTensor
open Filter Finset
open scoped Topology
private abbrev Arr := Fin 2 → Fin 2 → Fin 2 → ℝ
private abbrev Term := RankOneTrilinearTerm ℝ (Fin 2) (Fin 2) (Fin 2)
private abbrev locus (r : ℕ) := {S : Arr | HasTrilinearRankAtMost S r}
private abbrev zeroTerm : Term := ⟨0, 0, 0⟩

private lemma rank_three : HasTrilinearRankAtMost wTensor 3 := by
  let a : Fin 2 → ℝ := ![1, 0]
  let b : Fin 2 → ℝ := ![0, 1]
  let p : Term := ⟨b, a, a⟩
  let q : Term := ⟨a, b, a⟩
  let r : Term := ⟨a, a, b⟩
  refine ⟨[p, q, r], by decide, ?_⟩
  intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [wTensor, p, q, r, a, b, RankOneTrilinearTerm.eval]

private lemma two_terms {S : Arr} (h : HasTrilinearRankAtMost S 2) :
    ∃ p q : Term, ∀ i j k, S i j k = p.eval i j k + q.eval i j k := by
  obtain ⟨l, size, eq⟩ := h
  rcases l with _ | ⟨p,l⟩
  · exact ⟨zeroTerm, zeroTerm, by simpa [zeroTerm, RankOneTrilinearTerm.eval] using eq⟩
  rcases l with _ | ⟨q,l⟩
  · exact ⟨p, zeroTerm, by simpa [zeroTerm, RankOneTrilinearTerm.eval] using eq⟩
  have len : l.length = 0 := by simp only [List.length_cons] at size; omega
  obtain rfl := List.length_eq_zero_iff.mp len
  exact ⟨p, q, by simpa using eq⟩

-- Contract against a covector annihilating q's first factor. The resulting matrix
-- has rank at most one, while its determinant in W's coordinates is -(q.left 1)^2.
private lemma second_coord (p q : Term)
    (h : ∀ i j k, wTensor i j k = p.eval i j k + q.eval i j k) : q.left 1 = 0 := by
  let M (j k : Fin 2) := q.left 1 * wTensor 0 j k - q.left 0 * wTensor 1 j k
  have val (j k : Fin 2) : M j k =
      (q.left 1 * p.left 0 - q.left 0 * p.left 1) * p.middle j * p.right k := by
    dsimp [M]; rw [h, h]; unfold RankOneTrilinearTerm.eval; ring
  have det : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by simp only [val]; ring
  simpa [M, wTensor] using det

private lemma not_two : ¬ HasTrilinearRankAtMost wTensor 2 := by
  intro h; obtain ⟨p,q,e⟩ := two_terms h
  have qz := second_coord p q e
  have pz := second_coord q p (fun i j k ↦ (e i j k).trans (add_comm ..))
  have one := e 1 0 0; norm_num [wTensor, RankOneTrilinearTerm.eval, pz, qz] at one

private def minor (S : Arr) := S 0 0 0 * S 0 1 1 - S 0 0 1 * S 0 1 0

private lemma not_border_one : wTensor ∉ closure (locus 1) := by
  have closed : IsClosed {S : Arr | minor S = 0} := by
    apply isClosed_eq _ continuous_const; unfold minor; fun_prop
  have vanishes : locus 1 ⊆ {S | minor S = 0} := by
    intro S ⟨l, size, e⟩; change minor S = 0
    rcases l with _ | ⟨p,l⟩
    · simp [minor, e]
    · have z : l.length = 0 := by simp only [List.length_cons] at size; omega
      obtain rfl := List.length_eq_zero_iff.mp z
      simp [minor, e, RankOneTrilinearTerm.eval]; ring
  intro h; have zero : minor wTensor = 0 := closure_minimal vanishes closed h
  norm_num [minor, wTensor] at zero

-- Coefficients of the difference quotient of the cube of e₁ + t e₂, extended at zero.
private noncomputable def curve (t : ℝ) (i j k : Fin 2) : ℝ :=
  if i.val + j.val + k.val = 1 then 1 else
    if i.val + j.val + k.val = 2 then t else
      if i.val + j.val + k.val = 3 then t ^ 2 else 0

private lemma curve_zero : curve 0 = wTensor := by
  funext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [curve, wTensor]

private lemma curve_two {t : ℝ} (ht : t ≠ 0) : HasTrilinearRankAtMost (curve t) 2 := by
  let u : Fin 2 → ℝ := ![1, t]
  let v : Fin 2 → ℝ := ![1, 0]
  let p : Term := ⟨t⁻¹ • u, u, u⟩
  let q : Term := ⟨(-t⁻¹) • v, v, v⟩
  refine ⟨[p, q], by simp, ?_⟩
  intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [curve, p, q, u, v, RankOneTrilinearTerm.eval, ht]
  field_simp

private lemma border_two : wTensor ∈ closure (locus 2) := by
  have cont : Continuous curve := by
    apply continuous_pi; intro i; apply continuous_pi; intro j; apply continuous_pi; intro k
    unfold curve; split_ifs <;> fun_prop
  have lim := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [curve_zero] at lim; apply mem_closure_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with t ht; exact curve_two (ne_of_gt ht)

private noncomputable abbrev err (S : Arr) :=
  Real.sqrt (∑ i, ∑ j, ∑ k, (S i j k - wTensor i j k) ^ 2)

private lemma positive_error {S : Arr} (h : S ≠ wTensor) : 0 < err S := by
  obtain ⟨i, j, k, ne⟩ : ∃ i j k, S i j k ≠ wTensor i j k := by
    by_contra! eq; apply h; funext i j k; exact eq i j k
  apply Real.sqrt_pos.mpr
  apply sum_pos' (fun i _ ↦ sum_nonneg fun j _ ↦ sum_nonneg fun k _ ↦ sq_nonneg _)
  refine ⟨i, mem_univ i, sum_pos' (fun j _ ↦ sum_nonneg fun k _ ↦ sq_nonneg _) ?_⟩
  exact ⟨j, mem_univ j, sum_pos' (fun k _ ↦ sq_nonneg _) ⟨k, mem_univ k,
    sq_pos_of_ne_zero (sub_ne_zero.mpr ne)⟩⟩

end WTensor

open WTensor in
/-- **The real W-tensor has rank three and border rank two.** Let $W$ have coefficient one
at the three permutations of $(2,1,1)$ and zero elsewhere in the standard basis of three
real planes. It is a sum of at most $r$ simple tensors exactly when $r\ge3$. It lies in the
ordinary entrywise closure of such sums exactly when $r\ge2$.

Source: V. de Silva and L.-H. Lim, *Tensor rank and the ill-posedness of the best low-rank
approximation problem*, read in [arXiv:math/0607647v2](https://arxiv.org/pdf/math/0607647v2),
§4.2, Proposition 4.6, (4.4)–(4.5), and Lemma 4.7, (4.6), pp. 17–18, specialized to the
standard basis in each of three real planes. The exclusion of the rank-one closure is
verified here for these slices. -/
theorem wTensor_rank_and_border_rank (r : ℕ) :
    (HasTrilinearRankAtMost wTensor r ↔ 3 ≤ r) ∧
    (wTensor ∈ closure {S | HasTrilinearRankAtMost S r} ↔ 2 ≤ r) := by
  have mono {a b : ℕ} (le : a ≤ b) : locus a ⊆ locus b := by
    intro S hs; exact hs.mono le
  refine ⟨⟨fun h ↦ ?_, rank_three.mono⟩, ⟨fun h ↦ ?_, fun hr ↦ ?_⟩⟩
  · by_contra! small; exact not_two (h.mono (by omega))
  · by_contra! small; apply not_border_one
    exact closure_mono (mono (show r ≤ 1 by omega)) h
  · exact closure_mono (mono hr) border_two

open WTensor Finset in
/-- **The W-tensor has no best rank-two approximation.** Let $W$ be the real $2\times2\times2$
array with ones at the three permutations of $(2,1,1)$ and zeros elsewhere. The infimum of
$\|S-W\|_F$ over real tensors $S$ of rank at most two is zero, but each such tensor has
strictly positive error. The squared error is the sum of the eight squared entry differences.

Source: V. de Silva and L.-H. Lim, *Tensor rank and the ill-posedness of the best low-rank
approximation problem*, read in [arXiv:math/0607647v2](https://arxiv.org/pdf/math/0607647v2),
§4.2, Proposition 4.6 and (4.4)–(4.5), p. 17, in the standard-basis case. -/
theorem wTensor_frobenius_infimum_not_attained :
    let error := fun S : Fin 2 → Fin 2 → Fin 2 → ℝ ↦
      Real.sqrt (∑ i, ∑ j, ∑ k, (S i j k - wTensor i j k) ^ 2)
    IsGLB (error '' {S | HasTrilinearRankAtMost S 2}) 0 ∧
      ∀ S, HasTrilinearRankAtMost S 2 → 0 < error S := by
  change IsGLB (err '' locus 2) 0 ∧ _
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨S, _, rfl⟩; exact Real.sqrt_nonneg _
  · intro b hb; have c : Continuous err := by
      change Continuous (fun S : Arr ↦ Real.sqrt (∑ i, ∑ j, ∑ k, (S i j k - wTensor i j k) ^ 2))
      fun_prop
    have cl : IsClosed {S | b ≤ err S} := isClosed_le continuous_const c
    have lower : locus 2 ⊆ {S | b ≤ err S} := by intro S hs; exact hb ⟨S, hs, rfl⟩
    have e : b ≤ err wTensor := closure_minimal lower cl border_two
    simpa [err] using e
  · intro S hS; apply positive_error; rintro rfl; exact not_two hS

end Cslib.Complexity.Algebraic
