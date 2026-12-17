/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.Algebra.Homology.PrimaryOperators.ComplexAction
public import Mathlib.Algebra.Homology.HomologicalComplexKernels
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Actual primary kernel subcomplexes and original degree readouts

Let $\rho:S\to\operatorname{End}(K)$ act on an arbitrary-shape complex of
$R$-modules, with $S$ commutative. The primary subcomplex for $a\in S$ is
the native categorical kernel of the actual chain map $\rho(a)$.
Evaluation preserves this kernel. Its native module chart identifies degree
$i$ with $\ker\rho_i(a)$ and reads the inclusion as the original subtype map.
The differential is the restriction of the original differential of $K$.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.PrimaryOperators

universe uR uS uM uI

variable {R : Type uR} [Ring R] {S : Type uS} [CommRing S]
variable {I : Type uI} {c : ComplexShape I}
variable (K : HomologicalComplex (ModuleCat.{uM} R) c) (ρ : S →+* End K)

/-- **The primary subcomplex is the actual kernel of the original chain operator.**
For a representation $\rho$ on $K$ and $a\in S$, take the native kernel
$K_a=\ker\rho(a)$ in the category of complexes with the original shape.

Let $R$ be a ring, $S$ a commutative ring, and $\rho:S\to\operatorname{End}(K)$ a
representation on an arbitrary-shape complex $K$ of $R$-modules.

Source: derived here.
-/
abbrev primaryKernel (a : S) : HomologicalComplex (ModuleCat.{uM} R) c :=
  kernel (ρ a).asHom

/-- **Canonical degree chart of the actual primary kernel subcomplex.**
For the original action $\rho$, evaluation and the native module kernel chart
identify $(K_a)_i$ with $\ker\rho_i(a)$ without choosing another complex.

Let $R$ be a ring, $S$ a commutative ring, and $\rho:S\to\operatorname{End}(K)$ a
representation on an arbitrary-shape complex $K$ of $R$-modules.

Source: derived here.
-/
def kernelDegreeIso (a : S) (i : I) :
    (primaryKernel K ρ a).X i ≅
      ModuleCat.of R (LinearMap.CoprimeOperators.kernel (degreeAction K ρ i) a) :=
  PreservesKernel.iso (HomologicalComplex.eval (ModuleCat.{uM} R) c i) (ρ a).asHom ≪≫
    ModuleCat.kernelIsoKer ((ρ a).asHom.f i)

/-- **The canonical degree chart reads the actual kernel inclusion.**
For $K_a=\ker\rho(a)$, the degree chart followed by the original kernel
subtype inclusion is the degree component of the native complex inclusion.

Let $R$ be a ring, $S$ a commutative ring, and $\rho:S\to\operatorname{End}(K)$ a
representation on an arbitrary-shape complex $K$ of $R$-modules.

Source: derived here.
-/
@[reassoc (attr := simp)] theorem kernelDegreeIso_hom_subtype (a : S) (i : I) :
    (kernelDegreeIso K ρ a i).hom ≫
      ModuleCat.ofHom (LinearMap.CoprimeOperators.kernel (degreeAction K ρ i) a).subtype =
        (kernel.ι (ρ a).asHom).f i := by
  simp [kernelDegreeIso, PreservesKernel.iso_hom, Category.assoc]

/-- **Original value of every primary kernel degree element.**
For a chain representation $\rho$ and $x\in(K_a)_i$, the underlying value
of the canonical kernel chart is the original value of the native inclusion.

Let $R$ be a ring, $S$ a commutative ring, and $\rho:S\to\operatorname{End}(K)$ a
representation on an arbitrary-shape complex $K$ of $R$-modules.

Source: derived here.
-/
theorem kernelDegreeIso_val (a : S) (i : I) (x : (primaryKernel K ρ a).X i) :
    ((kernelDegreeIso K ρ a i).hom x : K.X i) = (kernel.ι (ρ a).asHom).f i x :=
  congrArg (fun f => f x) (kernelDegreeIso_hom_subtype K ρ a i)

/-- **The actual subcomplex differential is original kernel transport.**
For $K_a=\ker\rho(a)$, the degree charts identify its differential with
the original differential $d_{ij}$ restricted to the two degree kernels.
Membership follows from the actual chain-operator commutation law.

Let $R$ be a ring, $S$ a commutative ring, and $\rho:S\to\operatorname{End}(K)$ a
representation on an arbitrary-shape complex $K$ of $R$-modules.

Source: derived here.
-/
theorem kernelDegreeIso_d (a : S) (i j : I) (x : (primaryKernel K ρ a).X i) :
    (kernelDegreeIso K ρ a j).hom ((primaryKernel K ρ a).d i j x) =
      LinearMap.CoprimeOperators.kernelTransport
        (degreeAction K ρ i) (degreeAction K ρ j) (K.d i j).hom
        (fun b y => degreeAction_d K ρ b i j y) a ((kernelDegreeIso K ρ a i).hom x) := by
  apply Subtype.ext
  calc
    ((kernelDegreeIso K ρ a j).hom ((primaryKernel K ρ a).d i j x) : K.X j) =
        (kernel.ι (ρ a).asHom).f j ((primaryKernel K ρ a).d i j x) :=
      kernelDegreeIso_val K ρ a j _
    _ = K.d i j ((kernel.ι (ρ a).asHom).f i x) :=
      (congrArg (fun f => f x) ((kernel.ι (ρ a).asHom).comm i j)).symm
    _ = K.d i j ((kernelDegreeIso K ρ a i).hom x : K.X i) :=
      congrArg (K.d i j) (kernelDegreeIso_val K ρ a i x).symm
    _ = _ := rfl

/-- **Degreewise zero product action makes the actual chain operator zero.**
For a representation $\rho$, if the degree operator of $a$ is zero in every
degree of the original complex, then the actual chain map $\rho(a)$ is zero.

Let $R$ be a ring, $S$ a commutative ring, and $\rho:S\to\operatorname{End}(K)$ a
representation on an arbitrary-shape complex $K$ of $R$-modules.

Source: derived here.
-/
theorem action_asHom_eq_zero (a : S) (h : ∀ i, degreeAction K ρ i a = 0) :
    (ρ a).asHom = 0 := by
  ext i x
  exact congrArg (fun f : Module.End R (K.X i) => f x) (h i)

/-- **The actual kernel is the whole original complex for a degreewise zero action.**
For $a\in S$ with $\rho_i(a)=0$ in every degree, the canonical native
zero-kernel comparison identifies $K_a$ with the original complex $K$.
Its forward map is the original native kernel inclusion.

Let $R$ be a ring, $S$ a commutative ring, and $\rho:S\to\operatorname{End}(K)$ a
representation on an arbitrary-shape complex $K$ of $R$-modules.

Source: derived here.
-/
def wholeKernelIso (a : S) (h : ∀ i, degreeAction K ρ i a = 0) :
    primaryKernel K ρ a ≅ K :=
  kernelIsoOfEq (action_asHom_eq_zero K ρ a h) ≪≫ kernelZeroIsoSource

/-- **The zero-action whole-kernel comparison retains the original inclusion.**
For a representation $\rho$ whose degree $a$-operators are zero, the
canonical comparison $K_a\to K$ is precisely the actual kernel inclusion.

Let $R$ be a ring, $S$ a commutative ring, and $\rho:S\to\operatorname{End}(K)$ a
representation on an arbitrary-shape complex $K$ of $R$-modules.

Source: derived here.
-/
@[simp] theorem wholeKernelIso_hom (a : S) (h : ∀ i, degreeAction K ρ i a = 0) :
    (wholeKernelIso K ρ a h).hom = kernel.ι (ρ a).asHom := by
  simp [wholeKernelIso, kernelZeroIsoSource_hom]

end HomologicalComplex.PrimaryOperators
