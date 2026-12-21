/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


import MathlibExt.NumberTheory.NumberField.RayClass.InducedCharacter
import MathlibExt.NumberTheory.DirichletCharacter.PrimitiveEquiv
import MathlibExt.NumberTheory.NumberField.RayClass.ExactSequence

/-!
# Rational ray characters and the missing real place

Identify the narrow ray classes through positive generators. Dropping the real place
identifies opposite unit residues; hence the character descends precisely in even parity.
-/

noncomputable section
namespace MathlibExt.NumberTheory
open NumberField NumberField.Modulus
open scoped nonZeroDivisors

private abbrev O := 𝓞 ℚ
variable (m : ℕ) [NeZero m]
local notation "U" => (ZMod m)ˣ
private abbrev Places := Finset (RealPlace ℚ)
private def ratMod (s : Places) : Modulus ℚ :=
  ⟨⟨Ideal.span {(m:O)},mem_nonZeroDivisors_iff_ne_zero.mpr
    (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr (NeZero.ne m)))⟩,s⟩
private def rr (s : Places) : (O ⧸ ((ratMod m s).finitePart : Ideal O)) ≃+* ZMod m :=
  (Ideal.quotientEquiv _ (Ideal.span {(m:ℤ)}) Rat.ringOfIntegersEquiv (by
    change _=Ideal.map _ (Ideal.span {(m:O)})
    rw [Ideal.map_span,Set.image_singleton,map_natCast])).trans
      (Int.quotientSpanNatEquivZMod m)
private def ru (s : Places) := Units.mapEquiv (rr m s).toMulEquiv
private abbrev tau (s : Places) := residueSignToRayClassGroup (ratMod m s)
private def phi (s : Places) : U →* RayClassGroup (ratMod m s) :=
  (tau m s).comp ((1 : U →* (ratMod m s).infinitePart → Multiplicative (ZMod 2)).prod
    (ru m s).symm.toMonoidHom)
private def negData (s : Places) := integralUnitsToResidueSign (ratMod m s) (-1)
private lemma negResidue (s : Places) : (ru m s) (negData m s).2= -1 := by
  rw [negData,integralUnitsToResidueSign_apply,residueSignMap_apply,finiteResidueMap_apply_of_div_eq
    (ratMod m s) _ (-1:O) 1 (by simp) (by simp)
      (by simp [integralUnitsToRayElements,integralUnitsToFieldUnits])]
  apply Units.ext; simp [ru]
private lemma negSign (s : Places) (w : (ratMod m s).infinitePart) : (negData m s).1 w≠1 := by
  rw [negData,integralUnitsToResidueSign_apply]; change signAtRealPlace _ _ ≠ 1
  rw [ne_eq,signAtRealPlace_apply_eq_one_iff]; change ¬0<InfinitePlace.embedding_of_isReal _ (-1:ℚ)
  simp
private lemma tsur (s : Places) : Function.Surjective (tau m s) := by
  let : IsPrincipalIdealRing O := IsPrincipalIdealRing.of_surjective
    Rat.ringOfIntegersEquiv.symm.toRingHom Rat.ringOfIntegersEquiv.symm.surjective
  have c := card_classGroup_eq_one (R := O)
  have sub : Subsingleton (ClassGroup O) := Fintype.card_le_one_iff_subsingleton.mp c.le
  intro y; change y∈(tau m s).range
  rw [← MonoidHom.mulExact_iff.mp
    (residueSignToRayClassGroup_mulExact_rayClassToClassGroup (ratMod m s))]
  exact Subsingleton.elim _ _
private lemma negKer (s : Places) : tau m s (negData m s)=1 := by
  change negData m s ∈ (tau m s).ker; rw [residueSignToRayClassGroup_ker]; exact ⟨-1,rfl⟩
private lemma signs (u : Oˣ) : u=1 ∨ u= -1 := by
  have h := Int.isUnit_iff.mp (u.isUnit.map Rat.ringOfIntegersEquiv.toRingHom)
  rcases h with h|h
  · left; apply Units.ext; apply Rat.ringOfIntegersEquiv.injective; simpa using h
  · right; apply Units.ext; apply Rat.ringOfIntegersEquiv.injective; simpa using h
private lemma sur (s : Places) : Function.Surjective (phi m s) := by
  classical
  intro y; obtain ⟨⟨v,z⟩,rfl⟩ := tsur m s y
  by_cases hv : v=1
  · subst v; exact ⟨ru m s z,by
    change tau m s (1,(ru m s).symm (ru m s z)) = _; rw [MulEquiv.symm_apply_apply]⟩
  have vneg : v=(negData m s).1 := by
    obtain ⟨w,hw⟩ : ∃ w, v w≠1 := by simpa [funext_iff] using hv
    funext i; obtain rfl : w=i := Subsingleton.elim _ _
    exact (by decide : ∀ a b : Multiplicative (ZMod 2), a≠1 → b≠1 → a=b) _ _ hw (negSign m s _)
  refine ⟨ru m s (z/(negData m s).2),?_⟩
  change tau m s (1,(ru m s).symm (ru m s (z/(negData m s).2))) = tau m s (v,z)
  rw [MulEquiv.symm_apply_apply]; conv_lhs => rw [← mul_one (tau m s _),← negKer m s,← map_mul]
  congr 1; ext <;> simp [vneg]
private lemma ker (s : Places) (x : U) : phi m s x=1 ↔ x=1 ∨ (s=∅ ∧ x= -1) := by
  classical
  change (1,(ru m s).symm x)∈(tau m s).ker ↔ _; rw [residueSignToRayClassGroup_ker]
  constructor
  · rintro ⟨u,e⟩; rcases signs u with rfl|rfl
    · left; have h := congrArg Prod.snd e; simp only [map_one] at h
      exact (ru m s).symm.injective (by simpa using h.symm)
    · right; change negData m s=(1,(ru m s).symm x) at e
      refine ⟨Finset.eq_empty_iff_forall_notMem.mpr (fun w hw ↦
        negSign m s ⟨w,hw⟩ (congrFun (congrArg Prod.fst e) _)),?_⟩
      rw [← negResidue m s,e]; simp
  · rintro (rfl|⟨rfl,rfl⟩)
    · exact ⟨1,by simp⟩
    · refine ⟨-1,?_⟩; apply Prod.ext
      · funext i; exact (Finset.notMem_empty _ i.prop).elim
      · apply (ru m _).injective; rw [MulEquiv.apply_symm_apply]; exact negResidue m _


private abbrev inf : Places := {⟨Rat.infinitePlace,Rat.isReal_infinitePlace⟩}
private lemma dv : ratMod m ∅ ∣ ratMod m inf := ⟨le_rfl,by simp [ratMod]⟩
private def narrowEquiv : U ≃* RayClassGroup (ratMod m inf) :=
  MulEquiv.ofBijective _ ⟨(injective_iff_map_eq_one (phi m inf)).mpr fun x h ↦ by
    rcases (ker m inf x).mp h with h|⟨h,_⟩
    · exact h
    · exact (Finset.singleton_ne_empty _ h).elim,
    sur m inf⟩
private def charCircle (χ : DirichletCharacter ℂ m) : U →* Circle where
  toFun x := ⟨χ x,mem_sphere_zero_iff_norm.mpr (by
    have H : ‖χ (x:ZMod m)‖ ^ Fintype.card U = 1 := by
      rw [← norm_pow,←map_pow,←Units.val_pow_eq_pow_val,pow_card_eq_one,Units.val_one,
        map_one,norm_one]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one Fintype.card_ne_zero).mp
      (H.trans (one_pow _).symm))⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (χ.map_mul _ _)
private def charEquiv : DirichletCharacter ℂ m ≃ RayClassCharacter (ratMod m inf) where
  toFun χ := (charCircle m χ).comp (narrowEquiv m).symm.toMonoidHom
  invFun χ := MulChar.ofUnitHom ((Circle.toUnits.comp χ).comp (narrowEquiv m).toMonoidHom)
  left_inv χ := by
    apply MulChar.equivToUnitHom.injective; ext x
    change ((MulChar.ofUnitHom _) (x:ZMod m):ℂ)=χ x
    simp [charCircle]; rfl
  right_inv χ := by
    ext x; change (MulChar.ofUnitHom _ ((narrowEquiv m).symm x:ZMod m):ℂ)=(χ x:ℂ)
    simp

private lemma mark (s : Places) (n : ℕ) (hn : 0 < n) (hc : n.Coprime m) (z : U)
    (hz : (z : ZMod m) = n) : ∃ x : rayElements (ratMod m s), ((x:ℚˣ):ℚ)=n ∧
      rayElementClassMap (ratMod m s) x=phi m s z := by
  let a : ℚˣ := Units.mk0 n (by exact_mod_cast hn.ne')
  have mem : a∈rayElements (ratMod m s) := by
    apply mem_rayElements_of_valuation_eq_one; intro v hv
    change v.valuation ℚ (n:ℚ)=1
    rw [show (n:ℚ)=algebraMap O ℚ (n:O) by simp,v.valuation_eq_one_iff_notMem]
    intro h; have hm : (m:O)∈v.asIdeal := hv (Ideal.subset_span (by simp))
    have cop : IsCoprime (n:O) m := by
      simpa using (Nat.isCoprime_iff_coprime.mpr hc).map (algebraMap ℤ O)
    obtain ⟨r,t,e⟩ := cop
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (e ▸ v.asIdeal.add_mem
      (v.asIdeal.mul_mem_left r h) (v.asIdeal.mul_mem_left t hm)))
  let x : rayElements (ratMod m s) := ⟨a,mem⟩
  refine ⟨x,rfl,?_⟩; rw [← residueSignToRayClassGroup_residueSignMap]
  change tau m s (infiniteSignMap _ x,finiteResidueMap _ x)=tau m s (1,(ru m s).symm z)
  congr 1; apply Prod.ext
  · funext w; apply (signAtRealPlace_apply_eq_one_iff ..).mpr
    change 0 < InfinitePlace.embedding_of_isReal _ (n:ℚ); rw [map_natCast]; positivity
  · have un : IsUnit (Ideal.Quotient.mk ((ratMod m s).finitePart : Ideal O) (n:O)) := by
      apply (isUnit_map_iff (rr m s).toMulEquiv _).mp; change IsUnit (rr m s _)
      rw [map_natCast,map_natCast,← hz]; exact z.isUnit
    rw [finiteResidueMap_apply_of_div_eq _ _ (n:O) 1 un (by simp) (by simp [x,a])]
    apply (ru m s).injective; apply Units.ext; change rr m s _=_
    simp [ru,hz,IsUnit.unit_spec]

private lemma forget (z : U) : RayClassGroup.mapOfDvd (dv m) (narrowEquiv m z)=phi m ∅ z := by
  let n := (z:ZMod m).val+m
  have hn : 0<n := by dsimp [n]; have := NeZero.pos m; omega
  have hc : n.Coprime m := by simpa [n] using ZMod.val_coe_unit_coprime z
  have eqz : (z:ZMod m)=n := by simp [n]
  obtain ⟨a,ha,ca⟩ := mark m inf n hn hc z eqz
  obtain ⟨b,hb,cb⟩ := mark m ∅ n hn hc z eqz
  change RayClassGroup.mapOfDvd _ (phi m inf z)=_
  rw [← ca,← cb]; change rayClassMap _ _ = rayClassMap _ _
  congr 1; apply Subtype.ext
  have hab : (a:ℚˣ)=(b:ℚˣ) := Units.ext (ha.trans hb.symm)
  exact congrArg (toPrincipalIdeal O ℚ) hab

/-- **For rational ray characters, descent without the real place is even parity.**
The correspondence evaluates compatibly on every positive integer prime to the modulus.
Descent to the finite-only modulus is unique when it exists.

Source: Andrew V. Sutherland, MIT 18.785 *Number Theory I*, Fall 2021, Lecture 22,
Example 22.11, p. 5, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes22.pdf>. -/
theorem rational_ray_character_descends_without_infinity_iff_even :
    ∃ m₀ mI : Modulus ℚ, (m₀.finitePart : Ideal (𝓞 ℚ)) = Ideal.span {(m : 𝓞 ℚ)} ∧
      mI.finitePart = m₀.finitePart ∧ m₀.infinitePart = ∅ ∧
      mI.infinitePart = {⟨Rat.infinitePlace,Rat.isReal_infinitePlace⟩} ∧
      ∃ (h : m₀ ∣ mI) (e : DirichletCharacter ℂ m ≃ RayClassCharacter mI),
        (∀ (χ : DirichletCharacter ℂ m) (n : ℕ), 0 < n → n.Coprime m →
          ∃ x : rayElements mI, ((x : ℚˣ) : ℚ) = n ∧
            (e χ (rayElementClassMap mI x) : ℂ) = χ (n : ZMod m)) ∧
        ∀ χ : DirichletCharacter ℂ m, ((∃ ψ, (e χ).IsInducedBy ψ h) ↔ χ.Even) ∧
          ∀ ψ ψ', (e χ).IsInducedBy ψ h → (e χ).IsInducedBy ψ' h → ψ = ψ' := by
  classical
  refine ⟨ratMod m ∅,ratMod m inf,rfl,rfl,rfl,rfl,dv m,charEquiv m,?_,?_⟩
  · intro χ n hn hc; let z := (ZMod.isUnit_iff_coprime n m).mpr hc |>.unit
    obtain ⟨x,hx,eq⟩ := mark m inf n hn hc z (IsUnit.unit_spec _)
    refine ⟨x,hx,?_⟩; rw [eq]
    change χ (((narrowEquiv m).symm (narrowEquiv m z)):ZMod m)=_; simp [z]
  · intro χ; let f := phi m ∅; let g := charCircle m χ
    have ind (ψ : RayClassCharacter (ratMod m ∅)) : ((charEquiv m χ).IsInducedBy ψ (dv m)) ↔
        ∀ z, g z=ψ (f z) := by
      change _ = _ ↔ _; constructor
      · intro H z; have E := DFunLike.congr_fun H (narrowEquiv m z)
        change g ((narrowEquiv m).symm (narrowEquiv m z)) = ψ (RayClassGroup.mapOfDvd _ _) at E
        rwa [MulEquiv.symm_apply_apply,forget] at E
      · intro h; apply MonoidHom.ext; intro x; obtain ⟨z,rfl⟩ := (narrowEquiv m).surjective x
        change g ((narrowEquiv m).symm (narrowEquiv m z)) = ψ (RayClassGroup.mapOfDvd _ _)
        rw [MulEquiv.symm_apply_apply,forget]; exact h z
    have uniq (ξ ξ' : RayClassCharacter (ratMod m ∅)) (hξ : (charEquiv m χ).IsInducedBy ξ (dv m))
        (hξ' : (charEquiv m χ).IsInducedBy ξ' (dv m)) : ξ = ξ' := by
      apply MonoidHom.ext; intro y; obtain ⟨x,rfl⟩ := sur m ∅ y
      exact ((ind ξ).mp hξ x).symm.trans ((ind ξ').mp hξ' x)
    refine ⟨⟨?_, ?_⟩, uniq⟩
    · rintro ⟨ψ,h⟩; have E := ind ψ |>.mp h (-1)
      rw [show f (-1)=1 from (ker m ∅ _).mpr (Or.inr ⟨rfl,rfl⟩),map_one] at E
      exact congrArg (fun z : Circle ↦ (z:ℂ)) E
    · intro h
      have hk : f.ker ≤ g.ker := by
        intro x hx; rcases (ker m ∅ x).mp hx with rfl|⟨_,rfl⟩
        · exact g.map_one
        · apply Subtype.ext; exact h
      let ψ := f.liftOfRightInverseAux _ (sur m ∅).hasRightInverse.choose_spec g hk
      have hψ (x : U) : ψ (f x)=g x := MonoidHom.liftOfRightInverseAux_comp_apply ..
      exact ⟨ψ,(ind ψ).mpr (fun x ↦ (hψ x).symm)⟩

end MathlibExt.NumberTheory
