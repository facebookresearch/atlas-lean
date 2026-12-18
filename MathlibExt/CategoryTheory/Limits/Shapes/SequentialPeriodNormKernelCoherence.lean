/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodNormCokernelSequence

/-!
# The actual kernel refinement isomorphism and nonzero coefficient boundaries

An original zero homogeneous left limit gives the existing same-word period
kernel isomorphism. The repeated finite word has that same infinite extension,
so the original isomorphism compares its actual finite relations. Its forward
map is precisely the native norm-refinement kernel map, as both preserve the
original pair inclusion.

Separately, a monic first coefficient norm reflects nonzero boundary through the
actual quotient-refinement map and native connecting law. This nonzero-boundary
statement does not need the homogeneous left-limit hypothesis.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {R : Type uR} [Ring R]
  (M N : ModuleCat.{vM} R) (t : M ⟶ M) (d : ℕ) (hd : 0 < d)
  (w : Fin d → (N ⟶ M)) (k : ℕ) (hk : 0 < k)

/-- **The actual finite-word kernel refinement isomorphism.** For
\(M,N,t,d,w\), \(d>0\), \(k>0\), and zero of the original homogeneous left
limit, the original same-word period chart gives
\[
K_d\cong K_{dk}.
\]
The repeated word is the actual old cyclic word at the larger period. No
refinement-kernel isomorphism is an input hypothesis.

Source: derived here. -/
def refinementKernelIso (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    kernel (finiteRelation M N t d w) ≅
      kernel (finiteRelation M N t (d * k) (repeatedWord hd w k)) :=
  kernelIsoOfEq (relation_cyclic M N t d hd w).symm ≪≫
    finiteWordRepeatedPeriodKernelIso M N t d hd w k hk hleft ≪≫
      kernelIsoOfEq (relation_repeatedWord M N t d hd w k hk)

/-- **The actual refinement kernel isomorphism retains the original pair.**
Under the actual finite-word and original left-limit hypotheses,
\[
K_{d,k}.\mathrm{hom}\,\iota_{dk}=\iota_d.
\]
The proof uses the original same-word period inclusion and native kernel-equality
comparison maps.

Source: derived here. -/
@[reassoc]
theorem refinementKernelIso_hom_ι (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    (refinementKernelIso M N t d hd w k hk hleft).hom ≫
      kernel.ι (finiteRelation M N t (d * k) (repeatedWord hd w k)) =
    kernel.ι (finiteRelation M N t d w) := by
  simp [refinementKernelIso, Category.assoc, kernelIsoOfEq_hom_comp_ι,
    finiteWordRepeatedPeriodKernelIso_hom_ι]

/-- **The isomorphism forward map is the actual native norm-refinement map.**
Under the same \(M,N,t,d,w,k,hleft\) hypotheses,
\[
K_{d,k}.\mathrm{hom}=\operatorname{kernel.map}(1,N_{d,k}(t)).
\]
Both forward maps preserve the original actual pair inclusion.

Source: derived here. -/
theorem refinementKernelIso_hom (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    (refinementKernelIso M N t d hd w k hk hleft).hom =
      refinementKernelMap M N t d hd w k := by
  apply (cancel_mono (kernel.ι
    (finiteRelation M N t (d * k) (repeatedWord hd w k)))).1
  rw [refinementKernelIso_hom_ι, refinementKernelMap_ι]

/-- **The actual native refinement kernel map is invertible.** Under the
original homogeneous-left-limit vanishing and positive periods,
\[
\operatorname{IsIso}(\operatorname{kernel.map}(1,N_{d,k}(t))).
\]
This is derived from the original finite backward model and inclusion law.

Source: derived here. -/
theorem refinementKernelMap_isIso (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    IsIso (refinementKernelMap M N t d hd w k) := by
  rw [← refinementKernelIso_hom M N t d hd w k hk hleft]
  infer_instance

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement

namespace CategoryTheory.Limits.PeriodicGeneral.FiniteExact

open NormRefinement

variable {R : Type uR} [Ring R] {d : ℕ}
  (D : CoefficientSequence.{uR, vM} R d) (hd : 0 < d) (k : ℕ) (hk : 0 < k)

/-- **A monic first coefficient norm preserves a nonzero actual refined boundary.**
For actual short exact coefficient data \(D\), \(d>0\), and \(k>0\), assume
only monicity of \(N_{d,k}(t_1)\) and \(\partial_D\ne0\). Then
\[
\partial_{D^{[k]}}\ne0.
\]
The actual connecting law and monic native quotient-refinement map prove this;
no original left-limit vanishing or kernel-isomorphism premise is needed.

Source: derived here. -/
theorem refined_boundary_ne_zero [Mono (normMap D.t.τ₁ d k)]
    (hδ : D.boundary hd ≠ 0) : (D.refined hd k).boundary (Nat.mul_pos hd hk) ≠ 0 := by
  letI : Mono (D.firstRefinementQuotientMap hd k) :=
    refinementQuotientMap_mono D.M.X₁ D.N.X₁ D.t.τ₁ d hd (fun i => (D.w i).τ₁) k
  intro hz
  apply hδ
  apply (cancel_mono (D.firstRefinementQuotientMap hd k)).1
  rw [D.refinement_boundary_naturality hd k hk, hz, comp_zero, zero_comp]

end CategoryTheory.Limits.PeriodicGeneral.FiniteExact
