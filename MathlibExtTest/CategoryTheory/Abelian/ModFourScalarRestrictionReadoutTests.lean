/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.ScalarRestrictionProjectiveBoundaries
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutIntegerAction
public import MathlibExtTest.CategoryTheory.Abelian.ModFourNonexactSingleHomologyCoefficientTests
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Tactic.NormNum

/-!
# Exact scalar restriction with a genuinely nonprojective source image

Restrict the regular mod-four module along the actual integer cast homomorphism.
It is projective over mod four, while its restricted integer module is not projective:
a hypothetical lift of the identity through integer reduction would give a nonzero
integer killed by four. Exact faithful reflection nevertheless retains every original
unbounded free identity class. Multiplication by two is nonzero and noninvertible;
its readout kills a genuine nonzero doubled class and remains nonzero on the original
identity class. This distinguishes the epic-component hypothesis from exactness
and faithfulness of the scalar restriction itself.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourScalarRestrictionReadout

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourNonexactSingleHomologyCoefficient

private abbrev D := ModuleCat.{0} ℤ
private abbrev ρ : C ⥤ D := ModuleCat.restrictScalars (Int.castRingHom R)
private instance : ρ.Additive := by infer_instance
private instance : ρ.Faithful := by infer_instance
private instance : PreservesFiniteLimits ρ := by infer_instance
private instance : PreservesFiniteColimits ρ := by infer_instance
private instance : Projective P := by infer_instance

private def integerReduction : ModuleCat.of ℤ ℤ ⟶ ρ.obj P :=
  ModuleCat.ofHom
    { toFun := fun z => (z : R)
      map_add' := fun x y => by
        change ((x + y : ℤ) : R) = (x : R) + (y : R)
        exact Int.cast_add x y
      map_smul' := fun r z => by
        change ((r * z : ℤ) : R) = (r : R) * (z : R)
        exact Int.cast_mul r z }

private instance : Epi integerReduction := by
  rw [ModuleCat.epi_iff_surjective]
  intro x
  refine ⟨(x.val : ℤ), ?_⟩
  change ((x.val : ℤ) : R) = x
  simpa only [Int.cast_natCast] using ZMod.natCast_zmod_val x

/-- **The actual scalar restriction of the free mod-four source is nonprojective.**
Fix $R=\mathbb Z/4$, $C=\operatorname{ModuleCat}^{0}_R$, $P=R$ and native
$\rho=\operatorname{res}_{\mathbb Z\to R}:C\to\operatorname{ModuleCat}^{0}_{\mathbb Z}$.
Although $P$ is natively projective in $C$, $\rho P$ is not projective. The actual
epimorphism $\mathbb Z\to\rho P$ is integer reduction; a projective lift of
$\mathrm{id}_{\rho P}$ would have value $t(1)\in\mathbb Z$ with $4t(1)=0$
and $t(1)\bmod4=1$, a contradiction.

Source: derived here. -/
lemma restricted_free_not_projective : ¬ Projective (ρ.obj P) := by
  intro h
  letI := h
  obtain ⟨t, ht⟩ := Projective.factors (𝟙 (ρ.obj P)) integerReduction
  have h4 := t.hom.map_smul (4 : ℤ) (1 : R)
  have h40 : (4 : ℤ) • (1 : R) = 0 := by decide
  rw [h40, t.hom.map_zero] at h4
  change (0 : ℤ) = (4 : ℤ) * t (1 : R) at h4
  have ht1 : t (1 : R) = 0 :=
    (mul_eq_zero.mp h4.symm).resolve_left (by decide : (4 : ℤ) ≠ 0)
  have he := congrArg (fun f : ρ.obj P ⟶ ρ.obj P => f (1 : R)) ht
  change (t (1 : R) : R) = (1 : R) at he
  rw [ht1, Int.cast_zero] at he
  exact (by decide : (0 : R) ≠ 1) he

/-- **The actual normalized restricted identity class is defined in every integer degree.**
Let $R=\mathbb Z/4$, free projective $P=R$, $Z^n=P,d_Z=0$ for every
$n\in\mathbb Z$, and native integer scalar restriction $\rho$.
For the existing original class $x_n=[\mathrm{id}_P]$, define
$y_n=(\chi_\rho^{-1})^*\rho_*x_n$ in
$H^n\operatorname{Hom}(\rho P[0],\rho Z)$. Its source is the nonprojective
integer module $\rho P$.

Source: derived here. -/
def restrictedIdentityClass (n : ℤ) :
    CohomologyClass ((CochainComplex.singleFunctor D 0).obj (ρ.obj P))
      ((ρ.mapHomologicalComplex (.up ℤ)).obj zeroComplex) n :=
  CohomologyClass.precompAddHom
    ((HomologicalComplex.singleMapHomologicalComplex ρ (.up ℤ) 0).inv.app P)
    (CohomologyClass.mapFunctorAddHom ρ (identityClass n))

/-- **Exact faithful restriction retains the nonzero class despite nonprojective image.**
For $R=\mathbb Z/4$, free $P=R$, original $Z^n=P,d=0$, integer scalar restriction
$\rho$ and $n\in\mathbb Z$, the actual $y_n=(\chi_\rho^{-1})^*\rho_*[\mathrm{id}_P]$
is nonzero. The general criterion uses projectivity of the original $P$; the
preceding native control proves that $\rho P$ is not projective.

Source: derived here. -/
lemma restrictedIdentityClass_ne_zero (n : ℤ) : restrictedIdentityClass n ≠ 0 := by
  intro h
  exact identityClass_ne_zero n
    ((projectiveClass_exactFaithful_eq_zero ρ P zeroComplex n (identityClass n)).1 h)

private lemma zeroComplex_d (n : ℤ) : zeroComplex.d n (n + 1) = 0 :=
  CochainComplex.of_d (fun (_ : ℤ) => P) (fun _ => 0) n

private lemma zeroComplex_d_prev (n : ℤ) : zeroComplex.d (n - 1) n = 0 := by
  simpa only [show (n - 1) + 1 = n by omega] using zeroComplex_d (n - 1)

/-- **The actual doubled free class is an original native cycle.**
For $R=\mathbb Z/4$, projective $P=R$, original unbounded $Z^n=P,d=0$ and
$n\in\mathbb Z$, define $u_n=[2\,\mathrm{id}_P]$ in
$H^n\operatorname{Hom}(P[0],Z)$ using the actual single-source cocycle.
Its cycle equation follows from the original zero differential.

Source: derived here. -/
def doubledIdentityClass (n : ℤ) :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) zeroComplex n :=
  .mk (Cocycle.fromSingleMk (K := zeroComplex) ((2 : ℤ) • 𝟙 P)
    (zero_add n) (n + 1) rfl
    (by rw [zeroComplex_d, comp_zero]))

/-- **The doubled class is the actual integer multiple of the original identity class.**
Fix $R=\mathbb Z/4$, free $P=R$, unbounded $Z^n=P,d=0$ and $n\in\mathbb Z$.
For $x_n=[\mathrm{id}_P]$ and $u_n=[2\,\mathrm{id}_P]$ in the original native
quotient, $u_n=2x_n$. Native single-source scalar multiplication and quotient
descent preserve the written integer two.

Source: derived here. -/
lemma doubledIdentityClass_eq_smul (n : ℤ) :
    doubledIdentityClass n = (2 : ℤ) • identityClass n := by
  rw [doubledIdentityClass, identityClass, Cocycle.fromSingleMk_smul,
    CohomologyClass.mk_smul]

/-- **The actual doubled original class is nonzero in every integer degree.**
For $R=\mathbb Z/4$, free $P=R$, original unbounded $Z^n=P,d=0$ and
$n\in\mathbb Z$, $u_n=[2\,\mathrm{id}_P]\ne0$. A native boundary primitive
would have $b;0=2\,\mathrm{id}_P$, contradicted by evaluation at $1\in R$.
The class is therefore a genuine nonzero input for the coefficient kernel.

Source: derived here. -/
lemma doubledIdentityClass_ne_zero (n : ℤ) : doubledIdentityClass n ≠ 0 := by
  intro h
  have hb := (CohomologyClass.mk_eq_zero_iff
    (Cocycle.fromSingleMk (K := zeroComplex) ((2 : ℤ) • 𝟙 P)
      (zero_add n) (n + 1) rfl
      (by rw [zeroComplex_d, comp_zero]))).1 h
  obtain ⟨b, hb⟩ := (Cocycle.fromSingleMk_mem_coboundaries_iff (K := zeroComplex)
    ((2 : ℤ) • 𝟙 P) (zero_add n) (n + 1) rfl
    (by rw [zeroComplex_d, comp_zero]) (n - 1) (by omega)).1 hb
  rw [zeroComplex_d_prev, comp_zero] at hb
  have he := congrArg (fun f : P ⟶ P => f (1 : R)) hb
  change (0 : R) = (2 : R) at he
  exact (by decide : (0 : R) ≠ 2) he

/-- **The actual integer coefficient multiplies every restricted module by two.**
Fix $R=\mathbb Z/4$ and native $\rho=\operatorname{res}_{\mathbb Z\to R}$.
The natural transformation $\tau=2\,\mathrm{id}_\rho$ has actual component
$\tau_X=2\,\mathrm{id}_{\rho X}$. It is the native integer scalar action on
natural transformations, without any projectivity or invertibility assertion.

Source: derived here. -/
def twiceRestriction : ρ ⟶ ρ := (2 : ℤ) • 𝟙 ρ

/-- **The coefficient is nonzero on the actual restricted free source.**
For $R=\mathbb Z/4$, $P=R$, integer scalar restriction $\rho$ and
$\tau=2\,\mathrm{id}_\rho$, one has $\tau_P\ne0$. Its original value at
$1\in R$ is $2\in R$, which is nonzero.

Source: derived here. -/
lemma twiceRestriction_ne_zero : twiceRestriction.app P ≠ 0 := by
  intro h
  have he := congrArg (fun f : ρ.obj P ⟶ ρ.obj P => f (1 : R)) h
  change (2 : R) = (0 : R) at he
  exact (by decide : (2 : R) ≠ 0) he

/-- **The coefficient on the restricted free source is genuinely noninvertible.**
Fix $R=\mathbb Z/4$, $P=R$, integer scalar restriction $\rho$ and
$\tau=2\,\mathrm{id}_\rho$. The actual $\tau_P$ is not an isomorphism:
its value at $2\in R$ is zero, while the identity retains the nonzero two.

Source: derived here. -/
lemma twiceRestriction_not_isIso : ¬ IsIso (twiceRestriction.app P) := by
  intro h
  letI := h
  have he := IsIso.hom_inv_id (twiceRestriction.app P)
  have hv := congrArg (fun f : ρ.obj P ⟶ ρ.obj P => f (2 : R)) he
  change inv (twiceRestriction.app P) ((2 : ℤ) • (2 : R)) = (2 : R) at hv
  rw [show (2 : ℤ) • (2 : R) = 0 by decide] at hv
  rw [(inv (twiceRestriction.app P)).hom.map_zero] at hv
  exact (by decide : (0 : R) ≠ 2) hv

private lemma four_source_identity_zero : (4 : ℤ) • 𝟙 (ρ.obj P) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (4 : ℤ) • x = (0 : R)
  exact (by decide : ∀ x : R, (4 : ℤ) • x = 0) x

private lemma four_kills_readout {Y : D} (f : ρ.obj P ⟶ Y) : (4 : ℤ) • f = 0 := by
  calc
    _ = ((4 : ℤ) • 𝟙 (ρ.obj P)) ≫ f := by rw [zsmul_comp, Category.id_comp]
    _ = 0 := by rw [four_source_identity_zero, zero_comp]

/-- **The actual nonzero doubled class lies in the noninvertible coefficient kernel.**
For $R=\mathbb Z/4$, free $P=R$, unbounded $Z^n=P,d=0$, integer scalar
restriction $\rho$, $n\in\mathbb Z$, $x_n=[\mathrm{id}_P]$, $u_n=2x_n\ne0$
and $\tau=2\,\mathrm{id}_\rho$, the actual coefficient readout satisfies
$r_{\tau,P,Z,n}(u_n)=0$. The integer rectangle gives $4r_{\mathrm{id}}(x_n)$;
the original restricted source is killed by four, so every such homology morphism
is killed by four. Exact faithfulness alone does not make $\tau_P$ epic.

Source: derived here. -/
lemma twiceRestriction_doubled_readout_zero (n : ℤ) :
    coefficientHomologyReadout ρ ρ twiceRestriction P zeroComplex n
      (doubledIdentityClass n) = 0 := by
  rw [doubledIdentityClass_eq_smul]
  change coefficientHomologyReadout ρ ρ ((2 : ℤ) • 𝟙 ρ) P zeroComplex n
    ((2 : ℤ) • identityClass n) = 0
  rw [coefficientHomologyReadout_integer_rectangle,
    show (2 : ℤ) * 2 = 4 by norm_num]
  exact four_kills_readout _

/-- **The same noninvertible coefficient remains nonzero on the identity class.**
Fix $R=\mathbb Z/4$, free $P=R$, unbounded $Z^n=P,d=0$, integer restriction
$\rho$, $n\in\mathbb Z$ and $\tau=2\,\mathrm{id}_\rho$.
Then $r_{\tau,P,Z,n}(x_n)\ne0$. It equals the identity-coefficient readout of
the genuine nonzero $u_n=2x_n$; exact faithful reflection for the identity
component proves nonvanishing despite nonprojectivity of $\rho P$.

Source: derived here. -/
lemma twiceRestriction_identity_readout_ne_zero (n : ℤ) :
    coefficientHomologyReadout ρ ρ twiceRestriction P zeroComplex n
      (identityClass n) ≠ 0 := by
  intro h
  apply doubledIdentityClass_ne_zero n
  apply (coefficientHomologyReadout_reflects_zero ρ ρ (𝟙 ρ) P zeroComplex n
    (doubledIdentityClass n)).1
  rw [doubledIdentityClass_eq_smul, map_zsmul]
  change coefficientHomologyReadout ρ ρ ((2 : ℤ) • 𝟙 ρ) P zeroComplex n
    (identityClass n) = 0 at h
  rw [coefficientHomologyReadout_integer_coefficient] at h
  exact h

end MathlibExtTest.ModFourScalarRestrictionReadout
