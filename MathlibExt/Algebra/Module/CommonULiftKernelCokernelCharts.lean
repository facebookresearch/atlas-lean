import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Actual kernel and cokernel coordinates for independently sized linear maps

Let `R` be a ring, and let `M`, `N` be independently sized `R`-modules. Fix one common
height \(H=\max(u_H,u_M,u_N)\). The original map \(f:M\to_RN\) becomes the actual native
module morphism between `ULift.{H} M` and `ULift.{H} N` by the canonical down/up linear
equivalences. Its kernel is represented by `ULift.{H} f.ker`, and its cokernel by
`ULift.{H} (N / f.range)`.

Native exactness of the original kernel and quotient pairs, transported by the canonical
module equivalences, earns both universal properties. No kernel/cokernel comparison
isomorphism, flatness or exact functor is supplied as an input.

Source: native `ULift.moduleEquiv`, `ModuleCat.shortComplexOfConj_exact`, and the exact
short-complex kernel/cokernel universal properties.
-/

noncomputable section

namespace LinearMap

open CategoryTheory CategoryTheory.Limits

universe uR uM uN uH

variable {R : Type uR} [Ring R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)

/-- The original raw linear map in the one fixed common carrier module category. -/
def toCommonULiftHom.{uR, uM, uN, uH} :
    ModuleCat.of R (ULift.{max uH (max uM uN)} M) ⟶
      ModuleCat.of R (ULift.{max uH (max uM uN)} N) :=
  ModuleCat.ofHom
    ((ULift.moduleEquiv : ULift.{max uH (max uM uN)} N ≃ₗ[R] N).symm.toLinearMap.comp
      (f.comp (ULift.moduleEquiv : ULift.{max uH (max uM uN)} M ≃ₗ[R] M).toLinearMap))

/-- The down readout is the literal original raw map: \(f^\uparrow(x).down=f(x.down)\). -/
theorem toCommonULiftHom_down (x : ULift.{max uH (max uM uN)} M) :
    (toCommonULiftHom.{uR, uM, uN, uH} f x).down = f x.down := rfl

private theorem kernelPair_exact : Function.Exact f.ker.subtype f := by
  intro x
  constructor
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact y.property

private theorem cokernelPair_exact : Function.Exact f f.range.mkQ := by
  intro x
  exact Submodule.Quotient.mk_eq_zero

/-- The actual common-carrier kernel pair, using the original kernel subtype and raw
linear map transported by canonical down/up coordinates. -/
def commonULiftKernelComplex.{uR, uM, uN, uH} :
    ShortComplex (ModuleCat.{max uH (max uM uN)} R) :=
  ModuleCat.shortComplexOfConj
    (ULift.moduleEquiv : ULift.{max uH (max uM uN)} f.ker ≃ₗ[R] f.ker)
    (ULift.moduleEquiv : ULift.{max uH (max uM uN)} M ≃ₗ[R] M)
    (ULift.moduleEquiv : ULift.{max uH (max uM uN)} N ≃ₗ[R] N)
    f.ker.subtype f (kernelPair_exact f).linearMap_comp_eq_zero

/-- Original kernel element exactness earns exactness of the native common-carrier pair. -/
theorem commonULiftKernelComplex_exact :
    (commonULiftKernelComplex.{uR, uM, uN, uH} f).Exact :=
  ModuleCat.shortComplexOfConj_exact
    (ULift.moduleEquiv : ULift.{max uH (max uM uN)} f.ker ≃ₗ[R] f.ker)
    (ULift.moduleEquiv : ULift.{max uH (max uM uN)} M ≃ₗ[R] M)
    (ULift.moduleEquiv : ULift.{max uH (max uM uN)} N ≃ₗ[R] N)
    f.ker.subtype f (kernelPair_exact f)

/-- The original common-carrier kernel subtype is mono, through its actual down readout. -/
theorem commonULiftKernelComplex_mono_f :
    Mono (commonULiftKernelComplex.{uR, uM, uN, uH} f).f := by
  apply (ModuleCat.mono_iff_injective _).2
  intro x y hxy
  apply ULift.ext
  apply Subtype.ext
  exact congrArg ULift.down hxy

/-- The actual common-carrier kernel fork of the lifted original raw map. -/
def commonULiftKernelFork.{uR, uM, uN, uH} :
    KernelFork (toCommonULiftHom.{uR, uM, uN, uH} f) :=
  KernelFork.ofι (commonULiftKernelComplex.{uR, uM, uN, uH} f).f
    (commonULiftKernelComplex.{uR, uM, uN, uH} f).zero

/-- Kernel exactness and the original subtype monomorphism earn the actual kernel
universal property, without a supplied kernel comparison. -/
def commonULiftKernelIsLimit :
    IsLimit (commonULiftKernelFork.{uR, uM, uN, uH} f) := by
  letI := commonULiftKernelComplex_mono_f.{uR, uM, uN, uH} f
  exact (commonULiftKernelComplex_exact.{uR, uM, uN, uH} f).fIsKernel

/-- The original raw kernel in common coordinates identifies with the chosen categorical
kernel by native uniqueness of the two earned kernel cones. -/
def commonULiftKernelIso :
    ModuleCat.of R (ULift.{max uH (max uM uN)} f.ker) ≅
      kernel (toCommonULiftHom.{uR, uM, uN, uH} f) :=
  (commonULiftKernelIsLimit.{uR, uM, uN, uH} f).conePointUniqueUpToIso
    (kernelIsKernel (toCommonULiftHom.{uR, uM, uN, uH} f))

/-- The actual common-carrier cokernel pair, using the original raw map and native
quotient by its actual range. -/
def commonULiftCokernelComplex.{uR, uM, uN, uH} :
    ShortComplex (ModuleCat.{max uH (max uM uN)} R) :=
  ModuleCat.shortComplexOfConj
    (ULift.moduleEquiv : ULift.{max uH (max uM uN)} M ≃ₗ[R] M)
    (ULift.moduleEquiv : ULift.{max uH (max uM uN)} N ≃ₗ[R] N)
    (ULift.moduleEquiv : ULift.{max uH (max uM uN)} (N ⧸ f.range) ≃ₗ[R] (N ⧸ f.range))
    f f.range.mkQ (cokernelPair_exact f).linearMap_comp_eq_zero

/-- The native quotient kernel gives exactness of the actual common-carrier cokernel pair. -/
theorem commonULiftCokernelComplex_exact :
    (commonULiftCokernelComplex.{uR, uM, uN, uH} f).Exact :=
  ModuleCat.shortComplexOfConj_exact
    (ULift.moduleEquiv : ULift.{max uH (max uM uN)} M ≃ₗ[R] M)
    (ULift.moduleEquiv : ULift.{max uH (max uM uN)} N ≃ₗ[R] N)
    (ULift.moduleEquiv : ULift.{max uH (max uM uN)} (N ⧸ f.range) ≃ₗ[R] (N ⧸ f.range))
    f f.range.mkQ (cokernelPair_exact f)

/-- Original quotient representatives earn the common-carrier quotient epimorphism. -/
theorem commonULiftCokernelComplex_epi_g :
    Epi (commonULiftCokernelComplex.{uR, uM, uN, uH} f).g := by
  apply (ModuleCat.epi_iff_surjective _).2
  intro y
  rcases Submodule.mkQ_surjective f.range y.down with ⟨x, hx⟩
  refine ⟨ULift.up x, ?_⟩
  apply ULift.ext
  exact hx

/-- The actual common-carrier cokernel cofork of the lifted original raw map. -/
def commonULiftCokernelCofork.{uR, uM, uN, uH} :
    CokernelCofork (toCommonULiftHom.{uR, uM, uN, uH} f) :=
  CokernelCofork.ofπ (commonULiftCokernelComplex.{uR, uM, uN, uH} f).g
    (commonULiftCokernelComplex.{uR, uM, uN, uH} f).zero

/-- Native exactness and the original quotient epimorphism earn the actual cokernel
universal property in the common carrier category. -/
def commonULiftCokernelIsColimit :
    IsColimit (commonULiftCokernelCofork.{uR, uM, uN, uH} f) := by
  letI := commonULiftCokernelComplex_epi_g.{uR, uM, uN, uH} f
  exact (commonULiftCokernelComplex_exact.{uR, uM, uN, uH} f).gIsCokernel

/-- The chosen categorical cokernel identifies with the actual raw quotient in common
coordinates by uniqueness of the two earned cokernel cocones. -/
def commonULiftCokernelIso :
    cokernel (toCommonULiftHom.{uR, uM, uN, uH} f) ≅
      ModuleCat.of R (ULift.{max uH (max uM uN)} (N ⧸ f.range)) :=
  (cokernelIsCokernel (toCommonULiftHom.{uR, uM, uN, uH} f)).coconePointUniqueUpToIso
    (commonULiftCokernelIsColimit.{uR, uM, uN, uH} f)

end LinearMap
