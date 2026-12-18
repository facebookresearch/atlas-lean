/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceKernelImageObstruction
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.CategoryTheory.Limits.Shapes.Images

/-!
# The canonical image obstruction for every actual coefficient morphism

An arbitrary coefficient morphism in an Abelian category has its native
image factorization. The native kernel/cokernel short complexes of the two
factors are short exact by their actual epi/mono properties. Positive-degree
vanishing is therefore measured by the actual image-stage cokernel boundary;
degree-zero vanishing is a lift through the first factor's kernel.

These results reuse native image and short-complex constructors. No expected
image Iso, positive-degree mono reflection, or new factorization factory is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.SourceKernelExact

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y B D : C} (r : Retract X Y) (t : B ⟶ D)

/-- **Every killed positive-degree coefficient class has its canonical image-boundary obstruction.**
For `r : Retract X Y`, arbitrary `t : B ⟶ D`, `n+1=m`, and native image
factorization \(B\xrightarrow{p}\operatorname{im}t\xrightarrow{j}D\),
\(C_t(k)=0\iff\exists a\in K_r^n(\operatorname{coker}j),\ a\cdot[S_j]=C_p(k)\).
Here `S_j` is the actual native cokernel short exact sequence of the mono `j`.

Source: the native image factorization and earned source-kernel boundary exactness.
-/
theorem canonical_image_obstruction {n m : ℕ} (h : n + 1 = m)
    (k : sourceKernel r m B) :
    let S := ShortComplex.cokernelSequence (image.ι t)
    let hS : S.ShortExact := { exact := ShortComplex.cokernelSequence_exact _ }
    sourceKernelCoefficient r m t k = 0 ↔
      ∃ a : sourceKernel r n (cokernel (image.ι t)),
        sourceKernelRightComp r n hS.extClass h a =
          sourceKernelCoefficient r m (factorThruImage t) k := by
  let S := ShortComplex.cokernelSequence (image.ι t)
  let hS : S.ShortExact := { exact := ShortComplex.cokernelSequence_exact _ }
  have hf := congrArg
    (fun a : sourceKernel r m B →+ sourceKernel r m D => a k)
    (sourceKernelCoefficient_comp r m (factorThruImage t) (image.ι t))
  have ht : sourceKernelCoefficient r m t k =
      sourceKernelCoefficient r m (image.ι t)
        (sourceKernelCoefficient r m (factorThruImage t) k) := by
    simpa only [image.fac] using hf
  change sourceKernelCoefficient r m t k = 0 ↔
    ∃ a : sourceKernel r n (cokernel (image.ι t)),
      sourceKernelRightComp r n hS.extClass h a =
        sourceKernelCoefficient r m (factorThruImage t) k
  rw [ht]
  exact previous_boundary_lift_iff r hS h
    (sourceKernelCoefficient r m (factorThruImage t) k)

/-- **Every killed degree-zero coefficient class lifts through the kernel of its actual image
factor.**
For `r : Retract X Y` and arbitrary `t : B ⟶ D`, let `p=factorThruImage t`.
Then \(C_t(k)=0\iff\exists a\in K_r^0(\ker p),\ C_{\ker.\iota_p}(a)=k\).
The native mono image inclusion reflects degree-zero Ext, without a claim in positive degrees.

Source: the actual native kernel/cokernel short complexes and degree-zero coefficient criterion.
-/
theorem canonical_image_degree_zero (k : sourceKernel r 0 B) :
    sourceKernelCoefficient r 0 t k = 0 ↔
      ∃ a : sourceKernel r 0 (kernel (factorThruImage t)),
        sourceKernelCoefficient r 0 (kernel.ι (factorThruImage t)) a = k := by
  let p := factorThruImage t
  let j := image.ι t
  have hK : (ShortComplex.kernelSequence p).ShortExact :=
    { exact := ShortComplex.kernelSequence_exact _ }
  have hI : (ShortComplex.cokernelSequence j).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _ }
  exact coefficient_factorization_degree_zero
    (r := r) (i := kernel.ι p) (p := p) (j := j) (q := cokernel.π j)
    (hip := kernel.condition p) (hjq := cokernel.condition j)
    (h₁ := hK) (h₂ := hI) t (image.fac t).symm k

end CategoryTheory.Abelian.Ext.SourceKernelExact
