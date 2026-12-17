/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Actual boundary and homology objects give projective images and opcycles

For an actual short complex, the original boundary object
$B=\ker(Z\to H)$ is canonically its incoming differential image. Projectivity
of $H$ and of the outgoing differential image makes the original opcycle
object projective. These two facts identify the projective image and cokernel
of each incoming differential of an integer chain complex from its actual
boundary and homology objects, without any opposite-cycle relabelling.

Source: derived here.
-/

@[expose] public noncomputable section

universe u v w

namespace CategoryTheory.ShortComplex

open CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] (S : ShortComplex C)

/-- **Actual projective boundaries make the incoming differential image projective.**
For $B=\ker(S.\pi_H)$, the native exact sequence
$S.X_1\to S.Z\to S.H$ gives an epic map onto $B$. Its composite inclusion
into $S.X_2$ is the original incoming image, so projective $B$ gives projective
$\operatorname{im}(S.f)$.

Source: derived here. -/
lemma originalImage_projective_of_projective_boundary
    [Projective (kernel S.homologyπ)] : Projective (Abelian.image S.f) := by
  let T := ShortComplex.mk S.toCycles S.homologyπ S.toCycles_comp_homologyπ
  have hT : T.Exact := T.exact_of_g_is_cokernel S.homologyIsCokernel
  let F : MonoFactorisation S.f := {
    I := kernel S.homologyπ
    m := kernel.ι S.homologyπ ≫ S.iCycles
    e := kernel.lift S.homologyπ S.toCycles S.toCycles_comp_homologyπ
    fac := by rw [← Category.assoc, kernel.lift_ι, S.toCycles_i] }
  letI : Epi F.e := hT.epi_kernelLift
  letI : Epi (image.lift F) := epi_of_epi_fac (image.fac_lift F)
  letI : IsIso (image.lift F) := isIso_of_mono_of_epi (image.lift F)
  let e : Abelian.image S.f ≅ kernel S.homologyπ :=
    Abelian.imageIsoImage S.f ≪≫ asIso (image.lift F)
  exact Projective.of_iso e.symm inferInstance

/-- **Projective actual homology and outgoing image make the opcycles projective.**
The original sequence $0\to S.H\to S.O\to\operatorname{im}(S.g)\to0$
is short exact. An epic original opcycle projection identifies the image of
$S.O\to S.X_3$ with $\operatorname{im}(S.g)$. If both displayed end objects
are projective, its splitting makes the actual $S.O$ projective.

Source: derived here. -/
lemma originalOpcycles_projective_of_projective_image_homology
    [Projective (Abelian.image S.g)] [Projective S.homology] : Projective S.opcycles := by
  let F : MonoFactorisation S.g := {
    I := Abelian.image S.fromOpcycles
    m := Abelian.image.ι S.fromOpcycles
    e := S.pOpcycles ≫ Abelian.factorThruImage S.fromOpcycles
    fac := by rw [Category.assoc, Abelian.image.fac, S.p_fromOpcycles] }
  letI : Epi F.e := inferInstance
  letI : Epi (image.lift F) := epi_of_epi_fac (image.fac_lift F)
  letI : IsIso (image.lift F) := isIso_of_mono_of_epi (image.lift F)
  let e : Abelian.image S.g ≅ Abelian.image S.fromOpcycles :=
    Abelian.imageIsoImage S.g ≪≫ asIso (image.lift F)
  letI : Projective (Abelian.image S.fromOpcycles) := Projective.of_iso e inferInstance
  have w : S.homologyι ≫ Abelian.factorThruImage S.fromOpcycles = 0 := by
    apply (cancel_mono (Abelian.image.ι S.fromOpcycles)).1
    rw [Category.assoc, Abelian.image.fac, zero_comp]
    exact S.homologyι_comp_fromOpcycles
  let T := ShortComplex.mk S.homologyι (Abelian.factorThruImage S.fromOpcycles) w
  have hT : T.ShortExact :=
    { exact := T.exact_of_f_is_kernel
        (isKernelOfComp (Abelian.image.ι S.fromOpcycles) S.fromOpcycles
          S.homologyIsKernel w (Abelian.image.fac S.fromOpcycles))
      mono_f := inferInstance
      epi_g := inferInstance }
  let s := hT.splittingOfProjective
  exact Projective.of_iso s.isoBinaryBiproduct.symm inferInstance

end CategoryTheory.ShortComplex

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {ι : Type w} {c : ComplexShape ι} (K : HomologicalComplex C c)

/-- **Actual original boundaries give projective differential images.**
For an allowed incoming edge $i\to j$, the original image of $K.d_{ij}$
is projective when the original boundary object $\ker(K.\pi_{H,j})$ is projective.

Source: derived here. -/
lemma originalDifferentialImage_projective_of_boundary
    {i j : ι} (hij : c.Rel i j) [Projective (kernel (K.homologyπ j))] :
    Projective (Abelian.image (K.d i j)) := by
  have hi : c.prev j = i := c.prev_eq' hij
  subst i
  exact ShortComplex.originalImage_projective_of_projective_boundary (K.sc j)

end HomologicalComplex

namespace ChainComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] (K : ChainComplex C ℤ)

/-- **Actual projective boundaries and homology give projective chain opcycles.**
For the same original integer chain $K$, suppose every
$B_n=\ker(K.\pi_{H,n})$ and $H_n=K.\operatorname{homology}(n)$ is projective.
The native outgoing-image sequence then makes $K.\operatorname{opcycles}(n)$ projective.

Source: derived here. -/
lemma originalOpcycles_projective_of_boundaries_homology
    (hB : ∀ n : ℤ, Projective (kernel (K.homologyπ n)))
    (hH : ∀ n : ℤ, Projective (K.homology n)) (n : ℤ) : Projective (K.opcycles n) := by
  have hrel : (ComplexShape.down ℤ).Rel n (n - 1) := by
    change n - 1 + 1 = n
    exact sub_add_cancel n 1
  letI : Projective (kernel (K.homologyπ (n - 1))) := hB (n - 1)
  letI : Projective (Abelian.image (K.d n (n - 1))) :=
    HomologicalComplex.originalDifferentialImage_projective_of_boundary K hrel
  have hn : (ComplexShape.down ℤ).next n = n - 1 := ComplexShape.next_eq' hrel
  letI : Projective (Abelian.image (K.sc n).g) := by
    change Projective (Abelian.image (K.d n ((ComplexShape.down ℤ).next n)))
    rw [hn]
    infer_instance
  letI : Projective (K.sc n).homology := hH n
  exact ShortComplex.originalOpcycles_projective_of_projective_image_homology (K.sc n)

/-- **Actual projective boundaries and homology give the incoming cokernel.**
Under the same original hypotheses, the actual cokernel of
$K.d_{n+1,n}$ is projective. Its canonical object isomorphism is the original
opcycle cokernel, not the cycles of an opposite complex.

Source: derived here. -/
lemma originalIncomingCokernel_projective_of_boundaries_homology
    (hB : ∀ n : ℤ, Projective (kernel (K.homologyπ n)))
    (hH : ∀ n : ℤ, Projective (K.homology n)) (n : ℤ) :
    Projective (cokernel (K.d (n + 1) n)) := by
  have hrel : (ComplexShape.down ℤ).Rel (n + 1) n := by change n + 1 = n + 1; rfl
  have hn : (ComplexShape.down ℤ).prev n = n + 1 := ComplexShape.prev_eq' hrel
  let e : K.opcycles n ≅ cokernel (K.d (n + 1) n) :=
    (K.opcyclesIsCokernel (i := n + 1) (j := n) hn).coconePointUniqueUpToIso
      (cokernelIsCokernel (K.d (n + 1) n))
  exact Projective.of_iso e (originalOpcycles_projective_of_boundaries_homology K hB hH n)

end ChainComplex
