/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.Channels
public import Physlib.Relativity.PauliMatrices.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# The Fujiwara–Algoet conditions for a unital qubit map

A qubit map diagonal in the Pauli basis is completely positive exactly when its four Pauli
conjugation weights are nonnegative. The two absolute-value bounds describe the same tetrahedron.

## i. Overview

The basis is the identity followed by the Pauli matrices $X,Y,Z$. The three signed scalings are
arbitrary real numbers: positivity of the input map is not assumed.

## ii. Key results

`MatrixMap.fujiwara_algoet` gives the decomposition and the two equivalent tests for complete
positivity. `MatrixMap.exists_pauliDiagonal_channel_iff` characterizes the triples realized by
bundled unital quantum channels.

## iii. Table of contents

* A. The signed Pauli expansion
* B. Complete positivity and the four weights
* C. The criterion and the realizing channel

## iv. References

D. Braun, O. Giraud, I. Nechita, C. Pellegrini and M. Žnidarič, *A universal set of qubit
quantum channels*, Journal of Physics A: Mathematical and Theoretical 47 (2014), 135302,
[DOI](https://doi.org/10.1088/1751-8113/47/13/135302), read in arXiv:1306.0495v2, §III.A,
(10)–(17), pp. 7–8. They attribute (15) to A. Fujiwara and P. Algoet [41], not consulted here.
-/

@[expose] public section

noncomputable section
open Matrix Complex PauliMatrix
open scoped Matrix ComplexOrder
namespace MatrixMap

/-! ## A. The signed Pauli expansion -/

private abbrev Q := Fin 2
private abbrev M := Matrix Q Q ℂ
private abbrev L := MatrixMap Q Q ℂ
private def P : Fin 4 → M := ![1, σ1, σ2, σ3]

private lemma sa (i : Fin 4) : (P i)ᴴ = P i := by
  fin_cases i <;> simp [P, pauliMatrix_selfAdjoint]

private lemma invol (i : Fin 4) : P i * P i = 1 := by
  fin_cases i <;> simp [P, pauliMatrix_mul_self]

/-- **Signed Pauli weights of a diagonal qubit map.** For real scalings $x,y,z$ of the
three Pauli matrices, the weights in identity, $X,Y,Z$ order are one quarter of
$1+x+y+z$, $1+x-y-z$, $1-x+y-z$, and $1-x-y+z$, respectively. They sum to one but need
not be nonnegative.

Source: D. Braun, O. Giraud, I. Nechita, C. Pellegrini and M. Žnidarič, *A universal set of
qubit quantum channels*, Journal of Physics A: Mathematical and Theoretical 47 (2014), 135302,
[DOI](https://doi.org/10.1088/1751-8113/47/13/135302), read in
[arXiv:1306.0495v2, (11)–(17), p. 8](https://arxiv.org/pdf/1306.0495v2#page=8). -/
noncomputable def fujiwaraAlgoetWeights (x y z : ℝ) : Fin 4 → ℝ :=
  ![(1+x+y+z)/4, (1+x-y-z)/4, (1-x+y-z)/4, (1-x-y+z)/4]
private def mix (w : Fin 4 → ℝ) : L := ∑ i, (w i : ℂ) • MatrixMap.conj (P i)

private lemma mix_apply (w : Fin 4 → ℝ) (A : M) :
    mix w A = ∑ i, (w i : ℂ) • (P i * A * P i) := by
  simp only [mix, LinearMap.sum_apply, LinearMap.smul_apply, MatrixMap.conj_apply, sa]

private lemma total (x y z : ℝ) : ∑ i, fujiwaraAlgoetWeights x y z i = 1 := by
  simp [fujiwaraAlgoetWeights, Fin.sum_univ_four]; ring

private lemma traceP (w : Fin 4 → ℝ) (hw : ∑ i, w i = 1) : (mix w).IsTracePreserving := by
  intro A; rw [mix_apply, Matrix.trace_sum]
  simp only [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_cycle (P _) A (P _), invol, one_mul]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, hw, Complex.ofReal_one, one_mul]

private lemma action (x y z : ℝ) (i : Fin 4) :
    mix (fujiwaraAlgoetWeights x y z) (P i) = ((![1, x, y, z] i : ℝ) : ℂ) • P i := by
  rw [mix_apply]; apply Matrix.ext; intro a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    norm_num [P, fujiwaraAlgoetWeights, Fin.sum_univ_four, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.smul_apply,
      PauliMatrix.pauliMatrix, Matrix.one_apply, Complex.mul_re, Complex.mul_im] <;> ring

private lemma extP (F G : L) (h : ∀ i, F (P i) = G (P i)) : F = G := by
  apply LinearMap.ext; intro A
  let c : Fin 4 → ℂ :=
    ![(A 0 0 + A 1 1)/2, (A 0 1+A 1 0)/2, I*(A 0 1-A 1 0)/2, (A 0 0-A 1 1)/2]
  have decomp : A = ∑ i, c i • P i := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [P, c, PauliMatrix.pauliMatrix, Fin.sum_univ_four, Matrix.smul_apply, smul_eq_mul] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  rw [decomp]; simp only [map_sum, map_smul, h]

private lemma four (x y z : ℝ) :
    (∀ i, 0 ≤ fujiwaraAlgoetWeights x y z i) ↔ |x + y| ≤ 1 + z ∧ |x - y| ≤ 1 - z := by
  simp only [abs_le]; constructor
  · intro h; have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    norm_num [fujiwaraAlgoetWeights] at h0 h1 h2 h3; constructor <;> constructor <;> linarith
  · rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩ i; fin_cases i <;> norm_num [fujiwaraAlgoetWeights] <;> linarith

/-! ## B. Complete positivity and the four weights -/

private def bell (i : Fin 4) (p : Q × Q) := P i p.1 p.2

private lemma ortho (i j : Fin 4) : star (bell i) ⬝ᵥ bell j = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [bell, P, PauliMatrix.pauliMatrix, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply]

private lemma choi_conj (U : M) : (MatrixMap.conj U).choi_matrix =
    vecMulVec (fun p : Q × Q ↦ U p.1 p.2) (star (fun p : Q × Q ↦ U p.1 p.2)) := by
  apply Matrix.ext; intro ⟨a, b⟩ ⟨c, d⟩
  change (U * (Matrix.single b d 1 : M) * Uᴴ) a c = U a b * star (U c d)
  fin_cases b <;> fin_cases d <;>
    simp [Matrix.mul_apply, Matrix.single, conjTranspose_apply, Fin.sum_univ_two]

private lemma choi_mix (w : Fin 4 → ℝ) :
    (mix w).choi_matrix = ∑ i, (w i : ℂ) • vecMulVec (bell i) (star (bell i)) := by
  change MatrixMap.choi_equiv (∑ i, (w i : ℂ) • MatrixMap.conj (P i)) = _
  rw [map_sum]; simp only [map_smul, MatrixMap.choi_equiv_apply, choi_conj]; rfl

private lemma positive_iff (w : Fin 4 → ℝ) : (mix w).IsCompletelyPositive ↔ ∀ i, 0 ≤ w i := by
  constructor
  · intro h i
    have hq := ((MatrixMap.choi_PSD_iff_CP_map _).mp h).dotProduct_mulVec_nonneg (bell i)
    rw [choi_mix] at hq
    have he : ((∑ j, (w j : ℂ) • vecMulVec (bell j) (star (bell j))) *ᵥ bell i) =
        (2 * (w i : ℂ)) • bell i := by
      calc
        _ = (w i : ℂ) • (2 : ℂ) • bell i := by
          rw [Matrix.sum_mulVec]
          simp [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, ortho, ite_smul, smul_ite]
        _ = _ := by rw [smul_smul, mul_comm]
    rw [he, dotProduct_smul, ortho, ite_eq_left rfl, smul_eq_mul] at hq
    have hr := (Complex.nonneg_iff.mp hq).1; norm_num [Complex.mul_re] at hr; linarith
  · intro h; apply MatrixMap.IsCompletelyPositive.finset_sum; intro i
    exact (MatrixMap.conj_isCompletelyPositive (P i)).smul (by exact_mod_cast h i)

/-! ## C. The criterion and the realizing channel -/

/-- **Fujiwara–Algoet criterion for a unital Pauli-diagonal qubit map.** Suppose a complex-linear
map on two-by-two matrices fixes the identity and scales $X,Y,Z$ by $x,y,z$, respectively. It
preserves the trace, and on every matrix it equals the sum of the four Pauli conjugations with
the signed Pauli weights. Those weights sum to one. The map is completely positive exactly when
all four weights are nonnegative, equivalently when $|x+y|\le1+z$ and $|x-y|\le1-z$. Thus the sum
is a convex combination precisely in the completely positive case, including zero weights.

Source: D. Braun, O. Giraud, I. Nechita, C. Pellegrini and M. Žnidarič, *A universal set of
qubit quantum channels*, Journal of Physics A: Mathematical and Theoretical 47 (2014), 135302,
[DOI](https://doi.org/10.1088/1751-8113/47/13/135302), read in
[arXiv:1306.0495v2, §III.A, (11)–(17), p. 8](https://arxiv.org/pdf/1306.0495v2#page=8).
Braun et al. give the Choi eigenvalues, the equivalence and the tetrahedral decomposition, and
credit the criterion (15) to A. Fujiwara and P. Algoet [41], not consulted here. -/
theorem fujiwara_algoet (F : MatrixMap (Fin 2) (Fin 2) ℂ) (x y z : ℝ) (hI : F 1 = 1)
    (hX : F σ1 = (x : ℂ) • σ1) (hY : F σ2 = (y : ℂ) • σ2) (hZ : F σ3 = (z : ℂ) • σ3) :
    F.IsTracePreserving ∧
      (∀ A, F A = ∑ i : Fin 4, ((fujiwaraAlgoetWeights x y z i : ℝ) : ℂ) •
        ((![1, σ1, σ2, σ3] i) * A * (![1, σ1, σ2, σ3] i))) ∧
      (∑ i, fujiwaraAlgoetWeights x y z i = 1) ∧
      (F.IsCompletelyPositive ↔ ∀ i, 0 ≤ fujiwaraAlgoetWeights x y z i) ∧
      (F.IsCompletelyPositive ↔ |x + y| ≤ 1 + z ∧ |x - y| ≤ 1 - z) := by
  have he : F = mix (fujiwaraAlgoetWeights x y z) := by
    apply extP; intro i; rw [action]; fin_cases i
    · simpa [P] using hI
    · simpa [P] using hX
    · simpa [P] using hY
    · simpa [P] using hZ
  rw [he]
  exact ⟨traceP _ (total ..), mix_apply _, total .., positive_iff _,
    (positive_iff _).trans (four ..)⟩

/-- **Realizable signed Pauli scalings.** A trace-preserving completely positive qubit map
fixing the identity and scaling $X,Y,Z$ by prescribed real $x,y,z$ exists if and only if
$|x+y|\le1+z$ and $|x-y|\le1-z$. A Pauli mixture realizes every admissible triple, including
the boundary of the tetrahedron.

Source: D. Braun, O. Giraud, I. Nechita, C. Pellegrini and M. Žnidarič, *A universal set of
qubit quantum channels*, Journal of Physics A: Mathematical and Theoretical 47 (2014), 135302,
[DOI](https://doi.org/10.1088/1751-8113/47/13/135302), read in
[arXiv:1306.0495v2, §III.A, (15)–(17), p. 8](https://arxiv.org/pdf/1306.0495v2#page=8).
The authors attribute the complete-positivity conditions to Fujiwara and Algoet [41], not read.
This statement packages the realization as a quantum channel. -/
theorem exists_pauliDiagonal_channel_iff (x y z : ℝ) : (∃ F : CPTPMap (Fin 2) (Fin 2), F.map 1 = 1 ∧
    F.map σ1 = (x : ℂ) • σ1 ∧ F.map σ2 = (y : ℂ) • σ2 ∧ F.map σ3 = (z : ℂ) • σ3) ↔
    |x + y| ≤ 1 + z ∧ |x - y| ≤ 1 - z := by
  constructor
  · rintro ⟨F, hI, hX, hY, hZ⟩
    exact (fujiwara_algoet F.map x y z hI hX hY hZ).2.2.2.2.mp F.cp
  · intro h; let F := mix (fujiwaraAlgoetWeights x y z)
    let Λ : CPTPMap Q Q := {
      toLinearMap := F
      cp := (positive_iff _).mpr ((four ..).mpr h)
      TP := traceP _ (total ..)}
    refine ⟨Λ, ?_, ?_, ?_, ?_⟩
    · simpa [P] using action x y z 0
    · exact action x y z 1
    · exact action x y z 2
    · exact action x y z 3

end MatrixMap
