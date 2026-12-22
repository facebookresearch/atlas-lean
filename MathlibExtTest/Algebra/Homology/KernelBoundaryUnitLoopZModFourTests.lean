/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.KernelBoundaryRows
public import MathlibExt.Algebra.Homology.ZeroDifferentialBoundaryFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic

/-!
# A genuine one-point differential with nonzero integral residue boundary

The native shape `ComplexShape.refl Unit` permits a differential from the
only term to itself. On `ZMod 4` this differential is multiplication by two:
it is nonzero and its square is zero. The original boundary reader sends
the class lifted from one to the nonzero residue two. The actual scalar
endomorphism kills that boundary class, while both generic short exact rows
remain available at the native self edge.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace KernelBoundaryUnitLoopZModFourTests

/-- **Integer residue coefficient ring.**  The coefficient ring is $R=\mathbb Z/4\mathbb Z$.

Source: derived here. -/
abbrev R := ZMod 4
/-- **Regular residue module.** Work in modules over $R=\mathbb Z/4\mathbb Z$. The module $M$ is the
regular $R$-module $R$.

Source: derived here. -/
abbrev M : ModuleCat.{0} R := ModuleCat.of R R

/-- **Nonzero square-zero scalar differential.** Work in modules over $R=\mathbb Z/4\mathbb Z$. The
map $\delta:M\to M$ is multiplication by $2$. It is nonzero and satisfies $\delta^2=0$.

Source: derived here. -/
def δ : M ⟶ M := ModuleCat.ofHom (LinearMap.lsmul R R (2 : R))

theorem δ_apply (z : R) : δ.hom z = (2 : R) * z := rfl

theorem δ_square : δ ≫ δ = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (2 : R) * ((2 : R) * z) = 0
  rw [← mul_assoc, show (2 : R) * (2 : R) = 0 from by decide, zero_mul]

theorem δ_ne_zero : δ ≠ 0 := by
  intro h
  have e := congrArg (fun f : M ⟶ M => f.hom (1 : R)) h
  change δ.hom (1 : R) = 0 at e
  rw [δ_apply, mul_one] at e
  exact (show (2 : R) ≠ 0 from by decide) e

/-- **Actual single-degree loop complex.** Work in modules over $R=\mathbb Z/4\mathbb Z$. The
complex $K$ has the one-element reflexive shape, term $M$, and differential $\delta=2$ at its
loop.

Source: derived here. -/
def K : HomologicalComplex (ModuleCat.{0} R) (ComplexShape.refl Unit) where
  X _ := M
  d _ _ := δ
  shape i j hij := False.elim (hij (Subsingleton.elim i j))
  d_comp_d' _ _ _ _ _ := δ_square

/-- **Actual coefficient-two complex map.** Work in modules over $R=\mathbb Z/4\mathbb Z$. The
complex map $K\to K$ has component multiplication by $2$ on the original term $M$.

Source: derived here. -/
def coefficientTwo : K ⟶ K where
  f _ := δ
  comm' _ _ _ := rfl

/-- **Canonical loop boundary object.** Work in modules over $R=\mathbb Z/4\mathbb Z$. The object
$B$ is the canonical boundary $\ker(Z(K)\to H(K))$ of the loop complex with differential $2$.

Source: derived here. -/
abbrev B := K.boundaries ()

/-- **Original loop boundary inclusion.** Work in modules over $R=\mathbb Z/4\mathbb Z$. The reader
$B\to M$ is the composite of the canonical boundary and cycle inclusions.

Source: derived here. -/
def reader : B ⟶ M := HomologicalComplex.KernelBoundary.inclusion K ()

/-- **Original nonzero loop boundary class.** Work in modules over $R=\mathbb Z/4\mathbb Z$. Apply
the actual differential factor $M\to B$ to $1$. The resulting boundary class is read as $2$ in
$M$.

Source: derived here. -/
def boundaryClass : B :=
  (HomologicalComplex.KernelBoundary.toBoundary K () ()).hom (1 : R)

theorem boundaryClass_read : reader.hom boundaryClass = (2 : R) := by
  have h := congrArg (fun f : M ⟶ M => f.hom (1 : R))
    (HomologicalComplex.KernelBoundary.toBoundary_inclusion K () ())
  change reader.hom boundaryClass = (2 : R) at h
  exact h

theorem boundaryClass_ne_zero : boundaryClass ≠ 0 := by
  intro h
  have e := boundaryClass_read
  rw [h, LinearMap.map_zero] at e
  exact (show (2 : R) ≠ 0 from by decide) e.symm

theorem boundaryMap_coefficientTwo_zero :
    (HomologicalComplex.KernelBoundary.map coefficientTwo ()).hom boundaryClass = 0 := by
  have hreader : Mono reader := by
    dsimp [reader]
    infer_instance
  have hinj : Function.Injective reader.hom :=
    (ModuleCat.mono_iff_injective reader).mp hreader
  apply hinj
  rw [LinearMap.map_zero]
  have h := congrArg (fun f : B ⟶ M => f.hom boundaryClass)
    (HomologicalComplex.KernelBoundary.map_inclusion coefficientTwo ())
  change reader.hom ((HomologicalComplex.KernelBoundary.map coefficientTwo ()).hom
      boundaryClass) = δ.hom (reader.hom boundaryClass) at h
  rw [boundaryClass_read, δ_apply] at h
  exact h.trans (show (2 : R) * (2 : R) = 0 from by decide)

example : K.d () () = δ := rfl
example : δ.hom (1 : R) = (2 : R) := δ_apply 1
example : δ ≠ 0 := δ_ne_zero
example : δ ≫ δ = 0 := δ_square
example : reader.hom boundaryClass = (2 : R) := boundaryClass_read
example : boundaryClass ≠ 0 := boundaryClass_ne_zero
example : (HomologicalComplex.KernelBoundary.map coefficientTwo ()).hom boundaryClass = 0 :=
  boundaryMap_coefficientTwo_zero
example : (HomologicalComplex.KernelBoundary.cycleRow K ()).ShortExact :=
  HomologicalComplex.KernelBoundary.cycleRow_shortExact K ()
example : (HomologicalComplex.KernelBoundary.outgoingRow K () ()).ShortExact :=
  HomologicalComplex.KernelBoundary.outgoingRow_shortExact_of_rel K () () rfl

/-- **Actual zero-differential loop complex.** Work in modules over $R=\mathbb Z/4\mathbb Z$. The
complex $Z$ has the same one-element reflexive shape and term $M$ as $K$, with differential
zero.

Source: derived here. -/
def Z : HomologicalComplex (ModuleCat.{0} R) (ComplexShape.refl Unit) where
  X _ := M
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := CategoryTheory.Limits.zero_comp

/-- **Given zero complex in the native full category.** Work in modules over $R=\mathbb Z/4\mathbb
Z$. The original zero-differential complex $Z$ defines an object of the native full category of
zero-differential loop complexes.

Source: derived here. -/
def Zobject : HomologicalComplex.ZeroDifferential.Complexes
    (ModuleCat.{0} R) (ComplexShape.refl Unit) :=
  ⟨Z, fun _ _ => rfl⟩

example : IsZero ((HomologicalComplex.ZeroDifferential.boundaryFunctor
    (ModuleCat.{0} R) (ComplexShape.refl Unit) ()).obj Zobject) :=
  HomologicalComplex.ZeroDifferential.boundaryObject_isZero _ _ _ _

example : (HomologicalComplex.ZeroDifferential.cyclesIso
    (ModuleCat.{0} R) (ComplexShape.refl Unit) ()).hom.app Zobject = Z.iCycles () := rfl

example : HomologicalComplex.zeroDifferentialClassMap Z () Zobject.property ≫
    (HomologicalComplex.ZeroDifferential.homologyDegreeIso
      (ModuleCat.{0} R) (ComplexShape.refl Unit) ()).hom.app Zobject = 𝟙 M :=
  HomologicalComplex.ZeroDifferential.homologyIso_class _ _ _ _

example : ¬ HomologicalComplex.ZeroDifferential.objects
    (ModuleCat.{0} R) (ComplexShape.refl Unit) K := by
  intro h
  exact δ_ne_zero (h () ())

/-- **Nonnegative chain with nonzero boundaries at a missing edge.** Work in modules over $R=\mathbb
Z/4\mathbb Z$. The chain complex $N$ has term $M$ in every nonnegative degree and successive
differentials multiplication by $2$. Degree zero has no outgoing shape edge, although its
boundary object is nonzero.

Source: derived here. -/
def N : ChainComplex (ModuleCat.{0} R) ℕ :=
  ChainComplex.of (fun _ : ℕ => M) (fun _ => δ) (fun _ => δ_square)

theorem N_d_one_zero : N.d 1 0 = δ :=
  ChainComplex.of_d (fun _ : ℕ => M) (fun _ => δ) 0

/-- **Canonical degree-zero boundary of the chain.** Work in modules over $R=\mathbb Z/4\mathbb Z$.
The object $B_0(N)$ is the kernel of the original degree-zero cycle-to-homology projection of
the chain with all successive differentials $2$.

Source: derived here. -/
abbrev BN := N.boundaries 0

/-- **Original degree-zero boundary inclusion.** Work in modules over $R=\mathbb Z/4\mathbb Z$. The
reader $B_0(N)\to M$ is the canonical inclusion into the degree-zero term of $N$.

Source: derived here. -/
def Nreader : BN ⟶ M := HomologicalComplex.KernelBoundary.inclusion N 0

/-- **Actual boundary class at a missing outgoing edge.** Work in modules over $R=\mathbb Z/4\mathbb
Z$. Apply the original differential factor $N_1\to B_0(N)$ to $1$. The resulting class is read
as the nonzero residue $2$ in $N_0=M$.

Source: derived here. -/
def Nclass : BN := (HomologicalComplex.KernelBoundary.toBoundary N 1 0).hom (1 : R)

theorem Nclass_read : Nreader.hom Nclass = (2 : R) := by
  have hd := HomologicalComplex.KernelBoundary.toBoundary_inclusion N 1 0
  rw [N_d_one_zero] at hd
  have h := congrArg (fun f : M ⟶ M => f.hom (1 : R)) hd
  change Nreader.hom Nclass = (2 : R) at h
  exact h

theorem Nclass_ne_zero : Nclass ≠ 0 := by
  intro h
  have e := Nclass_read
  rw [h, LinearMap.map_zero] at e
  exact (show (2 : R) ≠ 0 from by decide) e.symm

theorem missing_edge_toBoundary_zero : HomologicalComplex.KernelBoundary.toBoundary N 0 0 = 0 := by
  apply (cancel_mono (HomologicalComplex.KernelBoundary.inclusion N 0)).1
  rw [HomologicalComplex.KernelBoundary.toBoundary_inclusion, CategoryTheory.Limits.zero_comp]
  exact N.shape 0 0 (by decide)

theorem missing_edge_not_epi : ¬ Epi (HomologicalComplex.KernelBoundary.toBoundary N 0 0) := by
  intro h
  letI : Epi (0 : M ⟶ BN) := by simpa only [missing_edge_toBoundary_zero] using h
  have hid : (𝟙 BN : BN ⟶ BN) = 0 :=
    (cancel_epi (0 : M ⟶ BN)).1 (by simp only [CategoryTheory.Limits.zero_comp])
  have e := congrArg (fun f : BN ⟶ BN => f.hom Nclass) hid
  change Nclass = 0 at e
  exact Nclass_ne_zero e

example : ¬ (ComplexShape.down ℕ).Rel 0 0 := by decide
example : Nreader.hom Nclass = (2 : R) := Nclass_read
example : ¬ Epi (HomologicalComplex.KernelBoundary.toBoundary N 0 0) := missing_edge_not_epi
example : ¬ (HomologicalComplex.KernelBoundary.outgoingRow N 0 0).ShortExact := by
  intro h
  exact missing_edge_not_epi h.epi_g

end KernelBoundaryUnitLoopZModFourTests
