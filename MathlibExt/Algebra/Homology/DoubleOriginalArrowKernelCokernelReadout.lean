/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DoubleOriginalArrowMap
public import MathlibExt.Algebra.Homology.DoubleKernelCokernelQuasiIsoCriterion

/-!
# Actual original-arrow kernel and cokernel readout of native two-term maps

The native double map of an original arrow square retains its original
object maps under the actual degree-zero/one term Isos. Its native
kernel and cokernel readers are consequently the original native maps.
The existing actual two-term charts give the kernel/cokernel criterion
for this constructed cochain map, without assuming a desired homology square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X₀ X₁ Y₀ Y₁ : C} {f : X₀ ⟶ X₁} {g : Y₀ ⟶ Y₁}

/-- **The actual native double map has the original source-object reader.**
Local data: $C$ is abelian with independent universes, and $f:X_0\to X_1$, $g:Y_0\to Y_1$
are the named original arrows. Their native integer doubles lie in degrees $0,1$.
For the original input square $(p,q)$, native term-Isos recover source/target readers,
and the actual kernel/cokernel reader maps use the native original objects.

Fix abelian $C$, original $f:X_0\to X_1$, $g:Y_0\to Y_1$ and
$p:X_0\to Y_0$, $q:X_1\to Y_1$ with $f;q=p;g$.
The native source-object reader of the constructed map is exactly $p$.

Source: derived here.
-/
theorem doubleOriginalArrowMap_read_zero (p : X₀ ⟶ Y₀) (q : X₁ ⟶ Y₁)
    (w : f ≫ q = p ≫ g) : doubleReadZero (doubleOriginalArrowMap p q w) = p := by
  rw [doubleReadZero, doubleOriginalArrowMap_zero]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The actual native double map has the original target-object reader.**
Local data: $C$ is abelian with independent universes, and $f:X_0\to X_1$, $g:Y_0\to Y_1$
are the named original arrows. Their native integer doubles lie in degrees $0,1$.
For the original input square $(p,q)$, native term-Isos recover source/target readers,
and the actual kernel/cokernel reader maps use the native original objects.

Fix $C,f,g,p,q,w$ as above. The actual native target-object reader is exactly $q$,
retaining the original source and target objects.

Source: derived here.
-/
theorem doubleOriginalArrowMap_read_one (p : X₀ ⟶ Y₀) (q : X₁ ⟶ Y₁)
    (w : f ≫ q = p ≫ g) : doubleReadOne (doubleOriginalArrowMap p q w) = q := by
  rw [doubleReadOne, doubleOriginalArrowMap_one]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The actual original-arrow map has the original native kernel map.**
Local data: $C$ is abelian with independent universes, and $f:X_0\to X_1$, $g:Y_0\to Y_1$
are the named original arrows. Their native integer doubles lie in degrees $0,1$.
For the original input square $(p,q)$, native term-Isos recover source/target readers,
and the actual kernel/cokernel reader maps use the native original objects.

Fix $C,f,g,p,q,w$ as above. Its actual native kernel reader equals
$\operatorname{ker.map}(f,g,p,q,w)$, with no expected induced-map premise.

Source: derived here.
-/
theorem doubleOriginalArrowMap_read_kernel (p : X₀ ⟶ Y₀) (q : X₁ ⟶ Y₁)
    (w : f ≫ q = p ≫ g) :
    doubleReadKernel (doubleOriginalArrowMap p q w) = kernel.map f g p q w := by
  apply (cancel_mono (kernel.ι g)).1
  rw [doubleReadKernel_inclusion, doubleOriginalArrowMap_read_zero]
  simp only [kernel.map, kernel.lift_ι]

/-- **The actual original-arrow map has the original native cokernel map.**
Local data: $C$ is abelian with independent universes, and $f:X_0\to X_1$, $g:Y_0\to Y_1$
are the named original arrows. Their native integer doubles lie in degrees $0,1$.
For the original input square $(p,q)$, native term-Isos recover source/target readers,
and the actual kernel/cokernel reader maps use the native original objects.

Fix $C,f,g,p,q,w$ as above. Its actual native cokernel reader equals
$\operatorname{coker.map}(f,g,p,q,w)$, with the native original quotients retained.

Source: derived here.
-/
theorem doubleOriginalArrowMap_read_cokernel (p : X₀ ⟶ Y₀) (q : X₁ ⟶ Y₁)
    (w : f ≫ q = p ≫ g) :
    doubleReadCokernel (doubleOriginalArrowMap p q w) = cokernel.map f g p q w := by
  apply (cancel_epi (cokernel.π f)).1
  rw [doubleReadCokernel_projection, doubleOriginalArrowMap_read_one]
  simp only [cokernel.map, cokernel.π_desc]

/-- **The actual original-arrow native double map has the exact kernel/cokernel criterion.**
Local data: $C$ is abelian with independent universes, and $f:X_0\to X_1$, $g:Y_0\to Y_1$
are the named original arrows. Their native integer doubles lie in degrees $0,1$.
For the original input square $(p,q)$, native term-Isos recover source/target readers,
and the actual kernel/cokernel reader maps use the native original objects.

Fix $C,f,g,p,q,w$ as above. The constructed native cochain map is a quasi-isomorphism iff
the two original native maps $\operatorname{ker.map}(p,q)$ and
$\operatorname{coker.map}(p,q)$ are Isos. The criterion retains the actual input square
and native chosen homology objects.

Source: derived here.
-/
theorem doubleOriginalArrowMap_quasiIso_iff (p : X₀ ⟶ Y₀) (q : X₁ ⟶ Y₁)
    (w : f ≫ q = p ≫ g) :
    QuasiIso (doubleOriginalArrowMap p q w) ↔
      IsIso (kernel.map f g p q w) ∧ IsIso (cokernel.map f g p q w) := by
  rw [double_quasiIso_iff_kernel_cokernel, doubleOriginalArrowMap_read_kernel,
    doubleOriginalArrowMap_read_cokernel]

end HomologicalComplex
