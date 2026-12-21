/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.TracelessRotation.Spectrum
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic

/-!
# Ordered diagonal representatives and their two gaps
-/

public noncomputable section
open Matrix Set Function Topology NNReal Polynomial
namespace Topology.TracelessRotation

local notation "G" => specialOrthogonalGroup (Fin 3) ℝ

/-- **Marked diagonal of a gap pair.** For $u=(u_1,u_2)$ the three entries
$\tfrac13(2u_1+u_2)$, $\tfrac13(u_2-u_1)$ and $\tfrac13(-u_1-2u_2)$, which sum to zero and
have consecutive differences $u_1$ and $u_2$. -/
@[expose]
def levels (u : ℝ≥0 × ℝ≥0) : Fin 3 → ℝ :=
  ![(2*u.1+u.2)/3,((u.2 : ℝ)-u.1)/3,(-(u.1 : ℝ)-2*u.2)/3]

lemma levels_sum (u : ℝ≥0 × ℝ≥0) : ∑ i, levels u i = 0 := by simp [levels,Fin.sum_univ_succ]; ring

lemma levels_order (u : ℝ≥0 × ℝ≥0) : Antitone (levels u) := by
  rw [Fin.antitone_iff_succ_le]; intro i; fin_cases i <;>
    simp [levels] <;> linarith [u.1.property,u.2.property]

/-- **Section of the gap quadrant.** The diagonal traceless symmetric matrix with entries
`levels u`. -/
@[expose]
def sectionMatrix (u : ℝ≥0 × ℝ≥0) : space :=
  ⟨diagonal (levels u),isHermitian_diagonal_iff.mpr (by simp [IsSelfAdjoint]),by
    rw [trace_diagonal,levels_sum]⟩

/-- **Diagonal gap readout.** The differences $A_{00}-A_{11}$ and $A_{11}-A_{22}$ of diagonal
entries, each truncated below at zero. It is a left inverse of `sectionMatrix`, not a spectral
readout of a nondiagonal matrix. -/
@[expose]
def readDiag (A : space) : ℝ≥0 × ℝ≥0 :=
  ((A.val 0 0 - A.val 1 1).toNNReal,(A.val 1 1 - A.val 2 2).toNNReal)

lemma gap_read (u : ℝ≥0 × ℝ≥0) : readDiag (sectionMatrix u) = u := by
  have h : levels u 0 - levels u 1 = u.1 ∧ levels u 1 - levels u 2 = u.2 := by
    simp [levels]; constructor <;> ring
  simp [readDiag,sectionMatrix,h]

lemma section_closed : IsClosedEmbedding sectionMatrix := by
  apply (show LeftInverse readDiag sectionMatrix from gap_read).isClosedEmbedding
  · have h (i : Fin 3) : Continuous (fun A : space => A.val i i) :=
      continuous_subtype_val.matrix_elem i i
    exact (continuous_real_toNNReal.comp ((h 0).sub (h 1))).prodMk
      (continuous_real_toNNReal.comp ((h 1).sub (h 2)))
  · unfold sectionMatrix; apply Continuous.subtype_mk; apply Continuous.matrix_diagonal
    apply continuous_pi; intro i; fin_cases i
    · change Continuous (fun u : ℝ≥0 × ℝ≥0 => (2*(u.1 : ℝ)+u.2)/3); fun_prop
    · change Continuous (fun u : ℝ≥0 × ℝ≥0 => ((u.2 : ℝ)-u.1)/3); fun_prop
    · change Continuous (fun u : ℝ≥0 × ℝ≥0 => (-(u.1 : ℝ)-2*u.2)/3); fun_prop

private lemma build_levels (d : Fin 3 → ℝ) (ord : Antitone d) (zero : ∑ i, d i = 0) :
    ∃ u : ℝ≥0 × ℝ≥0, levels u = d := by
  let u : ℝ≥0 × ℝ≥0 := (⟨d 0 - d 1,sub_nonneg.mpr (ord (by decide : (0 : Fin 3) ≤ 1))⟩,
    ⟨d 1 - d 2,sub_nonneg.mpr (ord (by decide : (1 : Fin 3) ≤ 2))⟩)
  use u; simp only [Fin.sum_univ_three] at zero; funext i; fin_cases i
  · change (2*(d 0-d 1)+(d 1-d 2))/3 = d 0; linarith
  · change ((d 1-d 2)-(d 0-d 1))/3 = d 1; linarith
  · change (-(d 0-d 1)-2*(d 1-d 2))/3 = d 2; linarith

private lemma poly_levels_inj {d e : Fin 3 → ℝ} (hd : Antitone d) (he : Antitone e)
    (h : (diagonal d).charpoly = (diagonal e).charpoly) : d = e := by
  have roots (v : Fin 3 → ℝ) : (diagonal v).charpoly.roots = (List.ofFn v : Multiset ℝ) := by
    rw [charpoly_diagonal,Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr (fun _ _ => Polynomial.X_sub_C_ne_zero _))]
    simp [List.ofFn_succ]
  have eq := congrArg Polynomial.roots h; rw [roots,roots,Multiset.coe_eq_coe] at eq
  exact List.ofFn_inj.mp (eq.eq_of_sortedGE hd.sortedGE_ofFn he.sortedGE_ofFn)

/-- **Two nonnegative gaps select the unique ordered diagonal in each rotation orbit.**
For real symmetric traceless three-by-three matrices, each rotation orbit contains exactly one
diagonal representative with nonincreasing entries. The consecutive differences of these
entries are arbitrary nonnegative real numbers and determine the representative uniquely.

Source: Derived here for the orbit classification posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.10x, printed p. 158.
-/
theorem unique_gaps (A : space) : ∃! u, A ∈ MulAction.orbit G (sectionMatrix u) := by
  let d := A.property.1.eigenvalues; let s := Tuple.sortDesc d
  have z : ∑ i, d (s i) = 0 := by
    rw [Equiv.sum_comp s]; exact A.property.1.trace_eq_sum_eigenvalues.symm.trans A.property.2
  obtain ⟨u,hu⟩ := build_levels (d ∘ s) (Tuple.antitone_sortDesc d) z
  have poly : A.val.charpoly = (sectionMatrix u).val.charpoly := by
    change _ = (diagonal (levels u)).charpoly
    rw [A.property.1.charpoly_eq,charpoly_diagonal,hu]
    exact (Equiv.prod_comp s fun i => X-C (d i)).symm
  refine ⟨u,(orbit_iff ..).mpr poly,?_⟩; intro v hv
  have eq := poly_levels_inj (levels_order v) (levels_order u)
    (((orbit_iff ..).mp hv).symm.trans poly)
  exact (gap_read v).symm.trans ((congrArg readDiag (Subtype.ext (congrArg diagonal eq))).trans
    (gap_read u))

end Topology.TracelessRotation
