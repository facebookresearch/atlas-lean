/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose
public import Mathlib.LinearAlgebra.Matrix.PosDef
import MathlibExt.LinearAlgebra.Matrix.StrictConvexQuadratic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Variational characterization of the parallel sum of two PSD matrices

The energy of a split $x=u+v$ is minimized when $Au=Bv$. The sum can be singular, but its
kernel is killed by both summands, so the balance equation is consistent. Its Moore–Penrose
solution provides a minimizing split and identifies the minimum with the parallel sum.
-/

public section

open MetaMathlibExt.Matrix

namespace Matrix
namespace ParallelEnergy

variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}

private lemma consistent (hA : A.PosSemidef) (hB : B.PosSemidef) (x : ι → ℝ) :
    B *ᵥ x ∈ Set.range (A + B).mulVec := by
  by_contra hn
  obtain ⟨v, hv, hp, _⟩ := exists_tendsto_quadratic_sub_linear_atBot_of_notMem_range
    (hA.add hB).isHermitian.isSymm hn
  have hq := congrArg (fun w ↦ v ⬝ᵥ w) hv
  simp only [add_mulVec, dotProduct_add, dotProduct_zero] at hq
  have hnn : 0 ≤ v ⬝ᵥ A *ᵥ v := by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg v
  have hbn : 0 ≤ v ⬝ᵥ B *ᵥ v := by simpa only [star_trivial] using hB.dotProduct_mulVec_nonneg v
  have he : B *ᵥ v = 0 := hB.dotProduct_mulVec_zero_iff.mp (by simp only [star_trivial]; linarith)
  rw [dotProduct_comm, hB.isHermitian.isSymm.dotProduct_mulVec_comm, he, dotProduct_zero] at hp
  exact (lt_irrefl _ hp)

private lemma expand (hB : B.PosSemidef) (x u : ι → ℝ) :
    u ⬝ᵥ A *ᵥ u + (x - u) ⬝ᵥ B *ᵥ (x - u) =
      u ⬝ᵥ (A + B) *ᵥ u - 2 * ((B *ᵥ x) ⬝ᵥ u) + x ⬝ᵥ B *ᵥ x := by
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, add_mulVec, dotProduct_add]
  rw [hB.isHermitian.isSymm.dotProduct_mulVec_comm (x := x) (y := u), dotProduct_comm (B *ᵥ x) u]
  ring

end ParallelEnergy

/-- **Attained minimum energy of a split and the Anderson–Duffin parallel sum.**
For real positive semidefinite matrices $A,B$ and a fixed vector $x$, the minimum of
$u^TAu+(x - u)^TB(x - u)$ over $u$ is $x^TA(A + B)^\dagger Bx$. The split with
$u=(A + B)^\dagger Bx$ attains it, and an arbitrary split attains it exactly when
$Au=B(x - u)$. The dagger denotes the Moore–Penrose inverse; $A+B$ need not be invertible.

Source: W. N. Anderson, Jr. and R. J. Duffin, *Series and parallel addition of matrices*,
Journal of Mathematical Analysis and Applications 26 (1969), 576–594, abstract, p. 576,
doi:10.1016/0022-247X(69)90200-5
(https://www.sciencedirect.com/science/article/pii/0022247X69902005), for the matrix formula;
Lemma 18 of the same paper, for the split infimum, as attributed by Hansen below (not read;
unverified).

Source: F. Hansen, *A note on the parallel sum*, Linear Algebra and its Applications 636
(2022), 69–76, doi:10.1016/j.laa.2021.11.013, §1, (1), p. 1, and §2, pp. 2–3 of
arXiv:2107.07935v3 (https://arxiv.org/pdf/2107.07935v3#page=2), for the split infimum and,
when $A$ and $B$ are positive definite, the minimizer $(A+B)^{-1}Bx$ and the balance condition
$Au=B(x - u)$ for a critical point.

Source: Zs. Tarcsay, *On the parallel sum of positive operators, forms, and functionals*,
Acta Mathematica Hungarica 147 (2015), 408–426, doi:10.1007/s10474-015-0533-6,
§1, (1.1), p. 1 of arXiv:1501.01922v1 (https://arxiv.org/pdf/1501.01922v1), for the split
infimum on a complex Hilbert space. The positive semidefinite case, where $A+B$ may be
singular, with the Moore–Penrose minimizer, its attainment, and the balance condition for
every minimizer, is derived here. -/
theorem isLeast_parallelSum_energy {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (x : ι → ℝ) :
    let E := fun u : ι → ℝ ↦ u ⬝ᵥ A *ᵥ u + (x - u) ⬝ᵥ B *ᵥ (x - u)
    let m := x ⬝ᵥ (A * (A + B).moorePenrose * B) *ᵥ x
    IsLeast (Set.range E) m ∧ E ((A + B).moorePenrose *ᵥ (B *ᵥ x)) = m ∧
      ∀ u, E u = m ↔ A *ᵥ u = B *ᵥ (x - u) := by
  intro E m
  let S := A + B
  let y := B *ᵥ x
  let w := S.moorePenrose *ᵥ y
  obtain ⟨z, hz⟩ := ParallelEnergy.consistent hA hB x
  change S *ᵥ z = y at hz
  have hw : S *ᵥ w = y := by
    change S *ᵥ (S.moorePenrose *ᵥ y) = y
    rw [← hz, mulVec_mulVec, mulVec_mulVec, (isMoorePenroseInverse_moorePenrose S).1]
  have balance (u : ι → ℝ) : S *ᵥ u = y ↔ A *ᵥ u = B *ᵥ (x - u) := by
    rw [show S = A + B from rfl, add_mulVec, mulVec_sub]; exact eq_sub_iff_add_eq.symm
  have val : E w = m := by
    dsimp only [E, m]; rw [← (balance w).mp hw, ← add_dotProduct, add_sub_cancel,
      ← mulVec_mulVec, ← mulVec_mulVec]
  have isMin (u : ι → ℝ) : IsMinOn E Set.univ u ↔ S *ᵥ u = y := by
    rw [← isMinOn_quadratic_sub_linear_iff (hA.add hB) y u, isMinOn_univ_iff, isMinOn_univ_iff]
    simp only [E, ParallelEnergy.expand hB, add_le_add_iff_right]; rfl
  have least : IsLeast (Set.range E) m := ⟨⟨w, val⟩, by
    rintro _ ⟨u, rfl⟩; rw [← val]; exact (isMinOn_univ_iff.mp ((isMin w).mpr hw)) u⟩
  refine ⟨least, val, fun u ↦ ?_⟩
  rw [← balance, ← isMin, isMinOn_univ_iff]; constructor
  · intro eq v; rw [eq]; exact least.2 ⟨v, rfl⟩
  · intro h; exact le_antisymm ((h w).trans_eq val) (least.2 ⟨u, rfl⟩)

end Matrix
