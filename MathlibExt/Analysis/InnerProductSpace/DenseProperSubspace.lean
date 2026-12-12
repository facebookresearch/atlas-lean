/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries

/-!
# A dense proper subspace of $\ell^2$

The finitely supported sequences form a subspace $M$ of $\ell^2$, spanned by the standard unit
vectors. Its orthogonal complement is $\{0\}$, yet $M$ is not all of $\ell^2$, because the
sequence $(1/(k+1))_k$ is square-summable with infinitely many nonzero terms. Consequently
$(M^\perp)^\perp=\ell^2\ne M$, so the identity $(M^\perp)^\perp=M$ for closed subspaces fails
for subspaces that are not closed.
-/

public section

open Submodule

namespace DenseProperSubspace

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The span of the standard unit vectors of $\ell^2$, i.e. the finitely supported sequences. -/
private noncomputable def finSpan : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
  span 𝕜 (Set.range fun k : ℕ ↦ lp.single 2 k (1 : 𝕜))

private theorem orthogonal_finSpan : (finSpan 𝕜)ᗮ = ⊥ := by
  change (span 𝕜 (Set.range fun k : ℕ ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 k (1 : 𝕜)))ᗮ = ⊥
  let B : HilbertBasis ℕ 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl 𝕜 _)
  have he (i : ℕ) : B i = lp.single 2 i (1 : 𝕜) := (B.repr_symm_single i).symm
  simp only [← funext he, ← Submodule.orthogonal_closure (span 𝕜 (Set.range B)), B.dense_span,
    top_orthogonal_eq_bot]

/-- Every element of the span of the unit vectors has finite support. -/
private theorem finite_support_of_mem {x : lp (fun _ : ℕ ↦ 𝕜) 2} (hx : x ∈ finSpan 𝕜) :
    {k | x k ≠ 0}.Finite := by
  classical
  induction hx using span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    refine (Set.finite_singleton j).subset fun k hk ↦ ?_
    by_contra hkj
    exact hk (by rw [lp.single_apply_ne 2 j _ hkj])
  | zero => simp
  | add y z _ _ hy hz =>
    refine (hy.union hz).subset fun k hk ↦ ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hk (by rw [lp.coeFn_add, Pi.add_apply, h.1, h.2, add_zero])
  | smul c y _ hy =>
    refine hy.subset fun k hk ↦ ?_
    by_contra h
    simp only [Set.mem_ofPred_eq, not_not] at h
    exact hk (by rw [lp.coeFn_smul, Pi.smul_apply, h, smul_zero])

/-- The square-summable sequence with terms $1/(k+1)$ for $k\ge0$, none of them zero. -/
private noncomputable def harmonic : lp (fun _ : ℕ ↦ 𝕜) 2 :=
  ⟨fun k ↦ ((1 / ((k : ℝ) + 1) : ℝ) : 𝕜), by
    refine memℓp_gen ?_
    simp only [RCLike.norm_ofReal, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs]
    have := (Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two
    refine ((summable_nat_add_iff 1 (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2)).mpr this).congr
      fun k ↦ ?_
    push_cast; rw [one_div_pow]⟩

private theorem harmonic_not_mem : harmonic 𝕜 ∉ finSpan 𝕜 := by
  intro h
  refine Set.infinite_univ (α := ℕ) ((finite_support_of_mem 𝕜 h).subset fun k _ ↦ ?_)
  change harmonic 𝕜 k ≠ 0
  simp only [harmonic, ne_eq, RCLike.ofReal_eq_zero, one_div, inv_eq_zero]
  positivity

/-- **A proper subspace of $\ell^2$ with zero orthogonal complement.** Over $\mathbb R$ or
$\mathbb C$, there is a subspace $M$ of the Hilbert space $\ell^2$ with $M\ne\ell^2$ and
$M^\perp=\{0\}$.

Source: Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0, Exercise 19.4,
p. 215, https://bass.math.uconn.edu/, asks for such a subspace. The hint on p. 452 points to
Example 19.8, p. 200, which gives the finitely supported sequences in $\ell^2$ and the sequence
$(1,1/2,1/3,\ldots)$ outside that subspace. The calculation $M^\perp=\{0\}$ is proved here. -/
theorem exists_ne_top_orthogonal_eq_bot :
    ∃ M : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2), M ≠ ⊤ ∧ Mᗮ = ⊥ :=
  ⟨finSpan 𝕜, fun h ↦ harmonic_not_mem 𝕜 (h ▸ mem_top), orthogonal_finSpan 𝕜⟩

/-- **The double orthogonal complement of a non-closed subspace can be larger.** Over
$\mathbb R$ or $\mathbb C$, there is a subspace $M$ of the Hilbert space $\ell^2$ with
$(M^\perp)^\perp\ne M$.

Source: Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0, Exercise 19.3,
p. 215, https://bass.math.uconn.edu/. This theorem answers only the counterexample part of the
exercise, not the identity for closed subspaces. The hint on p. 452 points to the finitely
supported sequences of Example 19.8, p. 200. The double-complement calculation is proved here. -/
theorem exists_orthogonal_orthogonal_ne :
    ∃ M : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2), Mᗮᗮ ≠ M := by
  refine ⟨finSpan 𝕜, fun h ↦ harmonic_not_mem 𝕜 ?_⟩
  rw [← h, orthogonal_finSpan, bot_orthogonal_eq_top]
  exact mem_top

end DenseProperSubspace
