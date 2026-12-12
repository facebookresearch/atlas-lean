/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


import MathlibExt.NumberTheory.Cyclotomic.IntermediateField
import MathlibExt.NumberTheory.GaussianResidueCardinality
import MathlibExt.NumberTheory.GaussianIntPrimeClassification
import MathlibExt.NumberTheory.NumberField.ImaginaryNormEuclideanObstruction
import MathlibExt.NumberTheory.NumberField.RayClass.ExactSequence

/-!
# The ray of modulus three in the Gaussian field

Since the Gaussian integers are a principal ideal domain with no real places, generators
present the finite ray group as residue units modulo global units. We identify this quotient
with the Galois group over the fourth roots in the twelfth cyclotomic field. The good-prime
rule is checked on the third root; its polynomial is separable at these primes.
-/

namespace MetaMathlibExt
open IsCyclotomicExtension NumberField Ideal Polynomial
noncomputable section

/-- The residue algebra of Gaussian integers modulo three, in the basis $1,i$. -/
public abbrev GaussianThreeResidue := QuadraticAlgebra (ZMod 3) (-1) 0
local notation "R" => GaussianThreeResidue
local notation "L" => CyclotomicField 12 ℚ
local instance kedTwelveCyclotomic : IsCyclotomicExtension {12} ℚ (CyclotomicField 12 ℚ) :=
  CyclotomicField.isCyclotomicExtension 12 ℚ
/-- A primitive twelfth root used to mark both subfields. -/
public abbrev gaussianRayZeta : CyclotomicField 12 ℚ := by
  let cyc : IsCyclotomicExtension {12} ℚ L := CyclotomicField.isCyclotomicExtension 12 ℚ
  exact zeta 12 ℚ L
local notation "z" => gaussianRayZeta
/-- The Gaussian subfield inside the twelfth cyclotomic field. -/
public abbrev GaussianInTwelve : IntermediateField ℚ (CyclotomicField 12 ℚ) :=
  IntermediateField.adjoin ℚ {gaussianRayZeta ^ 3}
local notation "K" => GaussianInTwelve

/-- Coordinatewise reduction of Gaussian integers. -/
public def gaussianReduceAtThree : GaussianInt →+* R where
  toFun a := ⟨a.re,a.im⟩
  map_zero' := by ext <;> simp
  map_one' := by decide
  map_add' _ _ := by ext <;> simp
  map_mul' x y := by ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul]

private lemma surj : Function.Surjective gaussianReduceAtThree := by
  intro ⟨a,b⟩; refine ⟨⟨a.val,b.val⟩,?_⟩; apply QuadraticAlgebra.ext
  · change (((a.val:ℤ):ZMod 3))=a; simp
  · change (((b.val:ℤ):ZMod 3))=b; simp
private lemma ker : RingHom.ker gaussianReduceAtThree = Ideal.span {(3:GaussianInt)} := by
  ext x; rw [RingHom.mem_ker,Ideal.mem_span_singleton]
  constructor
  · intro h
    have A : 3 ∣ x.re := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrArg QuadraticAlgebra.re h)
    have B : 3 ∣ x.im := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrArg QuadraticAlgebra.im h)
    obtain ⟨a,ha⟩ := A; obtain ⟨b,hb⟩ := B
    exact ⟨⟨a,b⟩,by ext <;> simp [ha,hb,Zsqrtd.re_mul,Zsqrtd.im_mul]⟩
  · rintro ⟨a,rfl⟩; rw [map_mul,show gaussianReduceAtThree 3=0 by decide,zero_mul]

private lemma normRed (x : GaussianInt) :
    (gaussianReduceAtThree x).norm = (x.norm.natAbs : ZMod 3) := by
  rw [← Int.cast_natCast, GaussianInt.abs_natCast_norm,QuadraticAlgebra.norm_def]
  change _ = ((x.re*x.re-(-1)*x.im*x.im:ℤ):ZMod 3); push_cast; dsimp [gaussianReduceAtThree]; ring

private def ni : Rˣ →* (ZMod 3)ˣ := Units.map QuadraticAlgebra.norm
private def gi : GaussianIntˣ := (Zsqrtd.isUnit_iff_norm_isUnit _).2
  (show IsUnit (⟨0,1⟩:GaussianInt).norm by decide) |>.unit
private lemma gi_val : (gi:GaussianInt) = ⟨0,1⟩ := IsUnit.unit_spec _
private def xi : Rˣ where
  val := ⟨1,1⟩
  inv := ⟨2,1⟩
  val_inv := by decide
  inv_val := by decide
private lemma twoUnits (t : (ZMod 3)ˣ) : t=1 ∨ t= -1 := by decide +revert
private lemma onto : Function.Surjective ni := by
  intro t; rcases twoUnits t with rfl|rfl
  · exact ⟨1,map_one _⟩
  · exact ⟨xi,by decide⟩
private lemma unit_norm (a : GaussianIntˣ) : (a.val.norm.natAbs : ℕ)=1 := by
  have H := (Zsqrtd.isUnit_iff_norm_isUnit _).1 a.isUnit
  exact Int.isUnit_iff_natAbs_eq.mp H
private lemma kernel_units : ni.ker = (Units.map gaussianReduceAtThree.toMonoidHom).range := by
  ext a; constructor
  · intro h; have hn := congrArg Units.val (show ni a=1 from h)
    obtain ⟨⟨r,s⟩,inv,hv,hi⟩ := a
    have aux : ∀ r s : ZMod 3, (⟨r,s⟩:R).norm=1 →
        (r=1 ∧ s=0) ∨ (r= -1 ∧ s=0) ∨ (r=0 ∧ s=1) ∨ (r=0 ∧ s= -1) := by decide
    rcases aux r s hn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨1,Units.ext rfl⟩
    · exact ⟨-1,Units.ext (by change gaussianReduceAtThree (-1)=(⟨-1,0⟩:R); decide)⟩
    · exact ⟨gi,Units.ext (by change gaussianReduceAtThree (gi:GaussianInt)=_; rw [gi_val]; rfl)⟩
    · refine ⟨-gi,Units.ext ?_⟩
      change gaussianReduceAtThree (-(gi:GaussianInt))=_; rw [gi_val]
      change gaussianReduceAtThree (-(⟨0,1⟩:GaussianInt))=(⟨0,-1⟩:R); decide
  · rintro ⟨u,rfl⟩; apply Units.ext
    change (gaussianReduceAtThree u.val).norm=1; rw [normRed,unit_norm]; rfl

private def red4 : (ZMod 12)ˣ →* (ZMod 4)ˣ :=
  Units.map (ZMod.castHom (by decide : 4∣12) _).toMonoidHom
private def red3 : (ZMod 12)ˣ →* (ZMod 3)ˣ :=
  Units.map (ZMod.castHom (by decide : 3∣12) _).toMonoidHom
private def gal := IsCyclotomicExtension.Rat.galEquivZMod 12 L
private lemma fixedI (σ : L ≃ₐ[ℚ] L) : σ∈GaussianInTwelve.fixingSubgroup ↔ red4 (gal σ)=1 := by
  have hz := zeta_spec 12 ℚ L
  have H (n : ℕ) : σ (z^n) = z^(n*(gal σ).val.val) := by
    rw [map_pow, IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq 12 L σ hz.pow_eq_one,
      ←pow_mul,mul_comm]; rfl
  have iff : σ (z^3) = z^3 ↔ red4 (gal σ)=1 := by
    rw [H,(hz.isOfFinOrder (by decide)).pow_eq_pow_iff_modEq,hz.eq_orderOf.symm]
    exact (by decide : ∀ u : (ZMod 12)ˣ, (3*u.val.val ≡ 3 [MOD 12]) ↔ red4 u=1) _
  constructor
  · exact fun h ↦ iff.mp ((IntermediateField.mem_fixingSubgroup_iff _ _).mp h _
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)))
  · intro h; rw [IntermediateField.mem_fixingSubgroup_iff]; intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem y hy => obtain rfl := Set.mem_singleton_iff.mp hy; exact iff.mpr h
    | algebraMap => exact σ.commutes _
    | add => simp_all
    | inv => simp_all
    | mul => simp_all

private def iso : Gal(L/K) ≃* (ZMod 3)ˣ := by
  let F := (red3.comp gal.toMonoidHom).comp
    (GaussianInTwelve.fixingSubgroup.subtype.comp
      GaussianInTwelve.fixingSubgroupEquiv.symm.toMonoidHom)
  apply MulEquiv.ofBijective F; constructor
  · intro a b h; apply GaussianInTwelve.fixingSubgroupEquiv.symm.injective
    apply Subtype.ext; apply gal.injective
    exact (by decide : ∀ u v : (ZMod 12)ˣ, red4 u=1 → red4 v=1 → red3 u=red3 v → u=v) _ _
      ((fixedI _).1 (GaussianInTwelve.fixingSubgroupEquiv.symm a).2)
      ((fixedI _).1 (GaussianInTwelve.fixingSubgroupEquiv.symm b).2) h
  · intro a
    obtain ⟨u,h4,h3⟩ := (by decide : ∀ a : (ZMod 3)ˣ, ∃ u : (ZMod 12)ˣ, red4 u=1 ∧ red3 u=a) a
    let σ := gal.symm u
    have fix : σ ∈ GaussianInTwelve.fixingSubgroup := (fixedI _).2 (by simpa [σ] using h4)
    exact ⟨GaussianInTwelve.fixingSubgroupEquiv ⟨σ,fix⟩,by simpa [F,σ] using h3⟩

private lemma apply_root (u : (ZMod 3)ˣ) : iso.symm u (z^4) = (z^4)^u.val.val := by
  let σ := GaussianInTwelve.fixingSubgroupEquiv.symm (iso.symm u)
  have hu : red3 (gal σ)=u := iso.apply_symm_apply u
  change σ.val (z^4) = _
  rw [map_pow,
    IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq 12 L _ (zeta_spec 12 ℚ L).pow_eq_one,
    ←pow_mul,←pow_mul,((zeta_spec 12 ℚ L).isOfFinOrder (by decide)).pow_eq_pow_iff_modEq,
    ←(zeta_spec 12 ℚ L).eq_orderOf]
  rw [←hu]; exact (by decide : ∀ a : (ZMod 12)ˣ, (a.val.val*4 ≡ 4*(red3 a).val.val [MOD 12])) _

/-- The Gaussian ray group of modulus three in its principal-ideal-domain presentation. -/
public abbrev GaussianThreeRay :=
  GaussianThreeResidueˣ ⧸ (Units.map gaussianReduceAtThree.toMonoidHom).range
private def ray : GaussianThreeRay ≃* Gal(L/K) :=
  ((QuotientGroup.quotientMulEquivOfEq kernel_units.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ni onto)).trans iso.symm

/-- The primitive twelfth root as an algebraic integer. -/
public abbrev gaussianRayIntegralZeta : 𝓞 L := by
  let cyc : IsCyclotomicExtension {12} ℚ L := CyclotomicField.isCyclotomicExtension 12 ℚ
  exact (zeta_spec 12 ℚ L).toInteger
local notation "rootInt" => gaussianRayIntegralZeta

private lemma ray_on_root (π : GaussianInt) (u : Rˣ) (hu : u.val = gaussianReduceAtThree π) :
    ray (QuotientGroup.mk u) (z^4) = (z^4)^(Nat.card (GaussianInt ⧸ span {π})) := by
  change iso.symm (ni u) (z^4) = _; rw [apply_root,GaussianInt.card_quotient_span]
  have hn : (ni u).val=(π.norm.natAbs : ZMod 3) := by change u.val.norm=_; rw [hu,normRed]
  rw [hn,ZMod.val_natCast,←pow_mul,←pow_mul,
    ((zeta_spec 12 ℚ L).isOfFinOrder (by decide)).pow_eq_pow_iff_modEq,
    ←(zeta_spec 12 ℚ L).eq_orderOf,GaussianInt.natAbs_norm_eq]
  simp only [sq]; exact Nat.ModEq.mul_left' 4 (Nat.mod_modEq _ _)

private lemma actualFrob (π : GaussianInt) (u : Rˣ) (hu : u.val = gaussianReduceAtThree π)
    (F T : Type*) [Field F] [Fintype F] [Field T] [Algebra F T]
    (b : GaussianInt →+* F) (hb : Function.Surjective b) (hker : RingHom.ker b = span {π})
    (r : 𝓞 L →+* T) (hi : r (rootInt ^ 3) = algebraMap F T (b Zsqrtd.sqrtd)) (a : 𝓞 L) :
    r (((ray (QuotientGroup.mk u)).restrictScalars ℚ) • a) = r a ^ Fintype.card F := by
  let σ := (ray (QuotientGroup.mk u)).restrictScalars ℚ
  let Φ := FiniteField.frobeniusAlgHom F T
  let f := (r.comp (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ)).toIntAlgHom
  let h := (Φ.toRingHom.comp r).toIntAlgHom
  have card : Nat.card (GaussianInt ⧸ span {π}) = Fintype.card F := by
    rw [←hker]; exact (Nat.card_congr (RingHom.quotientKerEquivOfSurjective hb).toEquiv).trans
      Nat.card_eq_fintype_card
  have hj : σ • (rootInt ^ 4) = (rootInt ^ 4) ^ Fintype.card F := by
    apply RingOfIntegers.ext; change (ray (QuotientGroup.mk u)) (z^4) = (z^4)^_
    rw [ray_on_root π u hu,card]
  have fix : σ • (rootInt ^ 3) = rootInt ^ 3 := by
    apply RingOfIntegers.ext; change ray (QuotientGroup.mk u) (z^3) = z^3
    exact (ray (QuotientGroup.mk u)).commutes
      (⟨z^3,IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩ : K)
  have Ieq : f (rootInt ^ 3) = h (rootInt ^ 3) := by
    change r (σ • _) = Φ (r _); rw [fix,hi,Φ.commutes]
  have Jeq : f (rootInt ^ 4) = h (rootInt ^ 4) := by
    change r (σ • _) = (r _)^(Fintype.card F); rw [hj,map_pow]
  have gen : (rootInt ^ 3)^3 * rootInt ^ 4 = rootInt := by
    apply RingOfIntegers.ext; change (z^3)^3*z^4=z
    rw [←pow_mul,←pow_add]; change z^(12+1)=z; rw [pow_succ,(zeta_spec 12 ℚ L).pow_eq_one,one_mul]
  suffices eq : f=h from congrArg (fun k : 𝓞 L →ₐ[ℤ] T ↦ k a) eq
  apply AlgHom.ext_of_adjoin_eq_top
    (IsCyclotomicExtension.Rat.adjoin_singleton_eq_top (zeta_spec 12 ℚ L))
  rintro _ rfl; change f rootInt = h rootInt
  conv_lhs => rw [←gen,map_mul,map_pow,Ieq,Jeq,←map_pow,←map_mul,gen]

private def gaussianO : GaussianInt ≃+* 𝓞 K := by
  let i : K := ⟨z^3,IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  have i4 : IsPrimitiveRoot (z^3) 4 := (zeta_spec 12 ℚ L).pow_of_dvd (by decide : 3≠0) (by decide)
  have prim : IsPrimitiveRoot i 4 :=
    i4.of_map_of_injective (f:=GaussianInTwelve.subtype) Subtype.val_injective
  have cyc : IsCyclotomicExtension {4} ℚ K :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin 4 ℚ L K i4).2 rfl
  have sq : prim.toInteger * prim.toInteger = ((-1:ℤ):𝓞 K) := by
    have two : IsPrimitiveRoot (prim.toInteger^2) 2 := prim.toInteger_isPrimitiveRoot.pow_of_dvd
      (by decide : 2≠0) (by decide)
    have e := two.pow_eq_one; have ne := two.ne_one (by decide)
    push_cast; rw [←sq]; exact (sq_eq_one_iff.mp e).resolve_left ne
  let a : GaussianInt →+* 𝓞 K := Zsqrtd.lift ⟨prim.toInteger,sq⟩
  apply RingEquiv.ofBijective a
  have gen : a Zsqrtd.sqrtd = prim.toInteger := by simp [a,Zsqrtd.lift]
  refine ⟨Zsqrtd.lift_injective _ (fun n h ↦ by nlinarith [sq_nonneg n]),?_⟩
  have H : Algebra.adjoin ℤ {prim.toInteger} ≤ a.toIntAlgHom.range :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨_,gen⟩)
  rw [IsCyclotomicExtension.Rat.adjoin_singleton_eq_top prim] at H
  exact fun x ↦ H (by trivial : x ∈ (⊤ : Subalgebra ℤ (𝓞 K)))

/-- The purely finite Gaussian modulus generated by three. -/
public def gaussianThreeModulus : NumberField.Modulus K :=
  ⟨⟨span {(3 : 𝓞 K)}, mem_nonZeroDivisors_iff_ne_zero.mpr (by simp)⟩,∅⟩

private def residueIso : (𝓞 K ⧸ (gaussianThreeModulus.finitePart : Ideal (𝓞 K))) ≃+* R := by
  let e := gaussianO.symm
  exact ((Ideal.quotientEquiv _ (span {(3:GaussianInt)}) e (by
    change _ = Ideal.map _ (span {(3:𝓞 K)})
    rw [Ideal.map_span,Set.image_singleton,map_ofNat])).trans
    (Ideal.quotEquivOfEq ker.symm)).trans (RingHom.quotientKerEquivOfSurjective surj)

/-- The residue-sign target at the purely finite modulus $(3)$, in Gaussian coordinates. -/
public def gaussianThreeResidueUnits : gaussianThreeModulus.ResidueSignTarget ≃* Rˣ := by
  let empty : IsEmpty gaussianThreeModulus.infinitePart := ⟨fun i ↦ Finset.notMem_empty _ i.2⟩
  exact MulEquiv.uniqueProd.trans (Units.mapEquiv residueIso.toMulEquiv)

private lemma residue_unit (u : (𝓞 K)ˣ) :
    gaussianThreeResidueUnits (gaussianThreeModulus.integralUnitsToResidueSign u) =
      Units.map gaussianReduceAtThree.toMonoidHom (Units.mapEquiv gaussianO.symm.toMulEquiv u) := by
  let m := gaussianThreeModulus
  rw [NumberField.Modulus.integralUnitsToResidueSign_apply]
  change Units.mapEquiv residueIso.toMulEquiv
    (m.finiteResidueMap (m.integralUnitsToRayElements u)) = _
  have unit := u.isUnit.map (Ideal.Quotient.mk (m.finitePart : Ideal (𝓞 K)))
  rw [m.finiteResidueMap_apply_of_div_eq _ u 1 unit isUnit_one (by simp; rfl)]
  apply Units.ext; simp only [Units.val_mul, Units.coe_mapEquiv,IsUnit.unit_spec]
  change residueIso (_ * _) = _; simp [m,residueIso]

private def trueRay : {J : gaussianThreeModulus.RayClassGroup ≃* GaussianThreeRay //
    ∀ v, J (gaussianThreeModulus.residueSignToRayClassGroup v) =
      QuotientGroup.mk (gaussianThreeResidueUnits v)} := by
  let m := gaussianThreeModulus
  have pid : IsPrincipalIdealRing (𝓞 K) :=
    IsPrincipalIdealRing.of_surjective gaussianO gaussianO.surjective
  have one (y : ClassGroup (𝓞 K)) : y=1 := by
    obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective y
    exact (ClassGroup.mk0_eq_one_iff I.2).2 inferInstance
  have C : Subsingleton (ClassGroup (𝓞 K)) := ⟨fun a b ↦ (one a).trans (one b).symm⟩
  obtain ⟨_,_,H,J,_⟩ := m.rayClass_residueSign_six_term_exact
  let g := m.residueSignToRayClassGroup
  have ontoG : Function.Surjective g := fun y ↦ (J y).mp (Subsingleton.elim _ _)
  let V := Units.map gaussianReduceAtThree.toMonoidHom
  have eq : g.ker.map gaussianThreeResidueUnits.toMonoidHom = V.range := by
    rw [show g.ker=m.integralUnitsToResidueSign.range from MonoidHom.mulExact_iff.mp H]
    ext x; constructor
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩; exact ⟨_,(residue_unit u).symm⟩
    · rintro ⟨u,rfl⟩; obtain ⟨v,rfl⟩ := (Units.mapEquiv gaussianO.symm.toMulEquiv).surjective u
      exact ⟨_,⟨v,rfl⟩,residue_unit v⟩
  let e₁ := QuotientGroup.quotientKerEquivOfSurjective g ontoG
  let e₂ := QuotientGroup.congr _ _ gaussianThreeResidueUnits eq
  refine ⟨e₁.symm.trans e₂,fun v ↦ ?_⟩
  change e₂ (e₁.symm (g v)) = _
  have back : e₁.symm (g v) = QuotientGroup.mk v := e₁.symm_apply_eq.mpr rfl
  rw [back]; rfl

private lemma good_inertia (T : Type*) [Field T] (h3 : (3 : T) ≠ 0) (r : 𝓞 L →+* T)
    (σ : Gal(L/K)) (h : ∀ a : 𝓞 L, r ((σ.restrictScalars ℚ) • a) = r a) : σ=1 := by
  have prim : IsPrimitiveRoot (rootInt ^ 4) 3 :=
    (zeta_spec 12 ℚ L).toInteger_isPrimitiveRoot.pow_of_dvd (by decide : 4≠0) (by decide)
  have eq := prim.geom_sum_eq_zero (by decide)
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one,pow_zero,pow_one] at eq
  have rel := congrArg r eq
  simp only [map_add,map_one,map_pow,map_zero] at rel
  have ne : r (rootInt ^ 4) ≠ 1 := by
    intro one; rw [map_pow] at one; rw [one] at rel; norm_num at rel; exact h3 rel
  have nz : r (rootInt ^ 4) ≠ 0 := by intro hz; rw [map_pow] at hz; rw [hz] at rel; norm_num at rel
  rcases twoUnits (iso σ) with u|u
  · apply iso.injective; simpa only [map_one] using u
  · have act : (σ.restrictScalars ℚ) • (rootInt ^ 4)=(rootInt ^ 4)^2 := by
      apply RingOfIntegers.ext; change σ (z^4)=(z^4)^2
      have H := apply_root (iso σ); rw [iso.symm_apply_apply,u] at H; exact H
    have H := h (rootInt ^ 4); rw [act,map_pow] at H
    exact (ne ((eq_zero_or_one_of_sq_eq_self H).resolve_left nz)).elim

private lemma exact_conductor (M : Ideal GaussianInt) (div : span {(3:GaussianInt)} ≤ M) :
    M = span {(3:GaussianInt)} ↔ ∀ (a b : GaussianInt) (u v : Rˣ),
      u.val = gaussianReduceAtThree a → v.val=gaussianReduceAtThree b →
      a-b∈M → ni u=ni v := by
  constructor
  · rintro rfl a b u v hu hv h
    rw [←ker,RingHom.mem_ker,map_sub,sub_eq_zero] at h
    exact congrArg ni (Units.ext (hu.trans (h.trans hv.symm)))
  · intro H; by_contra ne
    have prime : Prime (3:GaussianInt) :=
      (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 3).2 rfl
    have maximal := PrincipalIdealRing.isMaximal_of_irreducible prime.irreducible
    have top := (Ideal.isMaximal_def.mp maximal).2 _
      (lt_of_le_of_ne div (Ne.symm ne))
    have contra := H 1 (⟨1,1⟩:GaussianInt) 1 xi rfl rfl (by rw [top]; trivial)
    exact (by decide : ni 1 ≠ ni xi) contra

/-- **The Gaussian ray field at three is the twelfth cyclotomic field, with explicit Frobenius.**
The ray class field of $\mathbb Q(i)$ for the modulus $(3)$ is $\mathbb Q(\zeta_{12})=\mathbb
Q(i,\zeta_3)$, and $(3)$ is its conductor: the extension is nontrivial, so it does not descend to
modulus $1$. For a Gaussian prime $\pi$ not dividing $3$, the Frobenius of $(\pi)$ sends $\zeta_3$
to $\zeta_3^{N(\pi)}$. Two ideals $(\alpha),(\beta)$ prime to $3$ have the same ray class exactly
when $\alpha\equiv u\beta\pmod3$ for a unit $u$.

Source: posed as an exercise in Kiran S. Kedlaya, UCSD Math 204B, Winter 2021, Problem Set
10, problem 2, p. 1, <https://kskedlaya.org/math204b-win21/ps10.pdf#page=1>.
The field identification, norm character and reciprocity calculation are derived here. -/
public theorem gaussian_ray_class_field_at_three :
    Function.Surjective gaussianReduceAtThree ∧
    RingHom.ker gaussianReduceAtThree=span {(3:GaussianInt)} ∧
    (∃ J : gaussianThreeModulus.RayClassGroup ≃* GaussianThreeRay,
      ∀ v, J (gaussianThreeModulus.residueSignToRayClassGroup v) =
        QuotientGroup.mk (gaussianThreeResidueUnits v)) ∧ Prime (3:GaussianInt) ∧
    (∀ M : Ideal GaussianInt, span {(3:GaussianInt)} ≤ M →
      (M = span {(3:GaussianInt)} ↔ ∀ (a b : GaussianInt) (u v : Rˣ),
        u.val = gaussianReduceAtThree a → v.val=gaussianReduceAtThree b → a-b∈M →
          Units.map QuadraticAlgebra.norm u = Units.map QuadraticAlgebra.norm v)) ∧
    (∀ (T : Type*) [Field T], (3 : T) ≠ 0 → ∀ (r : 𝓞 L →+* T) (σ : Gal(L/K)),
      (∀ a : 𝓞 L, r ((σ.restrictScalars ℚ) • a) = r a) → σ=1) ∧
    (∀ b : R, b^4 = algebraMap (ZMod 3) R b.norm) ∧
    (∃ E : GaussianThreeRay ≃* Gal(L/K), Nat.card GaussianThreeRay=2 ∧
      (∀ (π : GaussianInt) (u : Rˣ), u.val = gaussianReduceAtThree π →
        E (QuotientGroup.mk u) (z^4) = (z^4)^(Nat.card (GaussianInt ⧸ span {π}))) ∧
      (∀ (π : GaussianInt) (u : Rˣ), u.val = gaussianReduceAtThree π →
        ∀ (F T : Type*) [Field F] [Fintype F] [Field T] [Algebra F T]
          (b : GaussianInt →+* F), Function.Surjective b → RingHom.ker b = span {π} →
          ∀ r : 𝓞 L →+* T, r (gaussianRayIntegralZeta^3) = algebraMap F T (b Zsqrtd.sqrtd) →
            ∀ a : 𝓞 L, r (((E (QuotientGroup.mk u)).restrictScalars ℚ) • a) =
              r a ^ Fintype.card F) ∧
      ∃ u : Rˣ, u.val = gaussianReduceAtThree (⟨1,1⟩:GaussianInt) ∧ E (QuotientGroup.mk u)≠1) := by
  refine ⟨surj,ker,⟨trueRay.1,trueRay.2⟩,
    (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 3).2 rfl,
    exact_conductor,good_inertia,?_,ray,?_,?_,?_,?_⟩
  · rintro ⟨x,y⟩
    exact (by decide : ∀ x y : ZMod 3, (⟨x,y⟩:R)^4=algebraMap _ _ (QuadraticAlgebra.norm
      (⟨x,y⟩:R))) x y
  · rw [Nat.card_congr (ray.trans iso).toEquiv, Nat.card_eq_fintype_card]; decide
  · exact ray_on_root
  · exact actualFrob
  · refine ⟨xi,rfl,?_⟩; intro h
    have := congrArg iso h; change iso (iso.symm (ni xi)) = iso 1 at this
    rw [iso.apply_symm_apply,map_one] at this; exact (by decide : ni xi ≠ 1) this

end
end MetaMathlibExt
