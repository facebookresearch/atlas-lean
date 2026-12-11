/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.SquareClasses
public import MathlibExt.RingTheory.DiscreteValuationRing.TotallyRamified
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.NumberTheory.Padics.RingHoms
import MathlibExt.RingTheory.DiscreteValuationRing.IntegralClosureComplete
import MathlibExt.RingTheory.RamificationInertia.Valuation
import Mathlib.Tactic

/-!
# The three quadratic extensions of the 3-adic field

The nonsquare classes of 2, 3 and 6 label actual subfields of a common closure. Reduction
and the parity of the valuation distinguish the unramified label from the two ramified
labels. The primitive eighth roots generate the first field, not either of the other two.
-/

namespace MathlibExt.NumberTheory
open IntermediateField Polynomial Module IsLocalRing IsDiscreteValuationRing
open scoped IntermediateField
noncomputable section
private abbrev F := ℚ_[3]
private abbrev A := ℤ_[3]
private abbrev P := (powMonoidHom 2 : Fˣ →* Fˣ).range

private lemma threeNonsquares : ¬IsSquare (2:F) ∧ ¬IsSquare (3:F) ∧ ¬IsSquare (6:F) := by
  let u := (show IsUnit (2:A) from PadicInt.isUnit_iff.mpr <|
    (PadicInt.norm_natCast_eq_one_iff (n := 2)).mpr (by decide)).unit
  have H : ((u:A):F) = 2 := by change ((2:ℤ_[3]):ℚ_[3]) = 2; exact map_ofNat (algebraMap A F) 2
  have h₂ := Padic.isSquare_zpow_mul_iff_of_ne_two (p := 3) (by decide) 0 u
  have h₃ := Padic.isSquare_zpow_mul_iff_of_ne_two (p := 3) (by decide) 1 1
  have h₆ := Padic.isSquare_zpow_mul_iff_of_ne_two (p := 3) (by decide) 1 u
  have U : PadicInt.toZMod (u:A) = 2 := by
    change PadicInt.toZMod (2:ℤ_[3]) = 2; exact map_ofNat PadicInt.toZMod 2
  have n₂ : ¬IsSquare (2:ZMod 3) := by decide
  have odd : ¬Even (1:ℤ) := by decide
  refine ⟨?_,?_,?_⟩ <;> intro h
  · exact n₂ (U ▸ (h₂.mp (by simpa [H] using h)).2)
  · exact odd (h₃.mp (by simpa using h)).1
  · exact odd (h₆.mp (by norm_num [H]; exact h)).1

private def rep3 (i : Fin 4) : Fˣ :=
  ![1,Units.mk0 2 (by norm_num),Units.mk0 3 (by norm_num),Units.mk0 6 (by norm_num)] i
private lemma rep3_surj : Function.Surjective (fun i ↦ (QuotientGroup.mk (rep3 i) : Fˣ ⧸ P)) := by
  let C := Fˣ ⧸ P
  have card : Nat.card C = 4 := Padic.card_units_quotient_squares_of_ne_two (p := 3) (by decide)
  have finiteC : Finite C := Nat.finite_of_card_ne_zero (by omega)
  apply ((Nat.bijective_iff_injective_and_card _).mpr ⟨?_,by simpa using card.symm⟩).surjective
  intro i j h
  obtain ⟨v,hv⟩ := QuotientGroup.eq_iff_div_mem.mp h
  have H := congrArg Units.val hv
  change v ^ 2 = rep3 i / rep3 j at hv
  replace H : (v:F)^2 = (rep3 i:F)/(rep3 j:F) := by exact_mod_cast hv
  have ns := threeNonsquares
  have no (d : F) (nd : ¬IsSquare d) (k : ℕ) (hk : (k:F)^2*((rep3 i:F)/(rep3 j:F)) = d) : False :=
    nd ⟨k*(v:F),by rw [← sq,mul_pow,H,hk]⟩
  fin_cases i <;> fin_cases j <;> first | rfl | exfalso
  · exact no 2 ns.1 2 (by change (2:F)^2*(1/2) = 2; norm_num [F])
  · exact no 3 ns.2.1 3 (by change (3:F)^2*(1/3) = 3; norm_num [F])
  · exact no 6 ns.2.2 6 (by change (6:F)^2*(1/6) = 6; norm_num [F])
  · exact no 2 ns.1 1 (by change (1:F)^2*(2/1) = 2; norm_num [F])
  · exact no 6 ns.2.2 3 (by change (3:F)^2*(2/3) = 6; norm_num [F])
  · exact no 3 ns.2.1 3 (by change (3:F)^2*(2/6) = 3; norm_num [F])
  · exact no 3 ns.2.1 1 (by change (1:F)^2*(3/1) = 3; norm_num [F])
  · exact no 6 ns.2.2 2 (by change (2:F)^2*(3/2) = 6; norm_num [F])
  · exact no 2 ns.1 2 (by change (2:F)^2*(3/6) = 2; norm_num [F])
  · exact no 6 ns.2.2 1 (by change (1:F)^2*(6/1) = 6; norm_num [F])
  · exact no 3 ns.2.1 1 (by change (1:F)^2*(6/2) = 3; norm_num [F])
  · exact no 2 ns.1 1 (by change (1:F)^2*(6/3) = 2; norm_num [F])

section
variable {Ω : Type} [Field Ω] [Algebra F Ω] [Algebra A Ω] [IsScalarTower A F Ω]
omit [Algebra A Ω] [IsScalarTower A F Ω] in
private lemma rootDegree {r : Ω} {d : F} (hr : r ^ 2 = algebraMap F Ω d) (ns : ¬IsSquare d) :
    finrank F F⟮r⟯ = 2 := by
  have irr := (irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two (a := d)).mpr
    (fun b hb ↦ ns ⟨b,by simpa [sq] using hb.symm⟩)
  have mon := monic_X_pow_sub_C d (by decide : 2≠0)
  have root : aeval r (X ^ 2-C d) = 0 := by simp [hr]
  have m := minpoly.eq_of_irreducible_of_monic irr root mon
  rw [IntermediateField.adjoin.finrank ⟨_,mon,root⟩,← m,natDegree_X_pow_sub_C]

omit [Algebra A Ω] [IsScalarTower A F Ω] in
private lemma quadExhaust (r s t : Ω) (hr : r ^ 2 = 2) (hs : s ^ 2 = 3) (ht : t ^ 2 = 6)
    (E : IntermediateField F Ω) (deg : finrank F E = 2) : E = F⟮r⟯ ∨ E = F⟮s⟯ ∨ E = F⟮t⟯ := by
  classical
  have fin : FiniteDimensional F E := finite_of_finrank_pos (deg ▸ Nat.zero_lt_two)
  have quad : Algebra.IsQuadraticExtension F E := ⟨deg⟩
  have prim : (primitiveRoots (finrank F E) F).Nonempty := by
    rw [deg]
    exact ⟨-1,(mem_primitiveRoots Nat.zero_lt_two).mpr (IsPrimitiveRoot.neg_one 0 (by decide))⟩
  obtain ⟨x,⟨d,hd⟩,hx⟩ := exists_root_adjoin_eq_top_of_isCyclic F E prim
  rw [deg] at hd
  have dx : d ≠ 0 := by
    rintro rfl
    have hx0 : x = 0 := by simpa using hd.symm
    rw [hx0] at hx
    have hbot : (⊥ : IntermediateField F E) = ⊤ := by simpa using hx
    have hr := congrArg (fun T : IntermediateField F E ↦ finrank F T) hbot
    simp [deg] at hr
  let u := Units.mk0 d dx
  obtain ⟨i,hi⟩ := rep3_surj (QuotientGroup.mk u)
  obtain ⟨v,hv⟩ := QuotientGroup.eq_iff_div_mem.mp hi
  have q := congrArg Units.val hv
  change (v:F)^2=(rep3 i:F)/d at q
  let root : Fin 4 → Ω := ![1,r,s,t]
  have rootSq (j : Fin 4) : root j ^2 = algebraMap F Ω (rep3 j:F) := by
    fin_cases j <;> simp [root,rep3,hr,hs,ht,map_ofNat]
  have eq : (algebraMap F Ω (v:F) * (x:Ω))^2 = root i ^2 := by
    have hd' : (x:Ω)^2 = algebraMap F Ω d := by simpa using congrArg Subtype.val hd.symm
    rw [mul_pow,hd',←map_pow,←map_mul,q,div_mul_cancel₀ _ dx,rootSq]
  have field : E = F⟮(x:Ω)⟯ := by
    have H := congrArg (IntermediateField.map E.val) hx
    have topEq : IntermediateField.map E.val ⊤ = E := by
      ext b
      exact ⟨fun ⟨a,_,h⟩ ↦ h ▸ a.2,fun h ↦ ⟨⟨b,h⟩,trivial,rfl⟩⟩
    simpa [IntermediateField.adjoin_map,Set.image_singleton,topEq] using H.symm
  have same : E = F⟮root i⟯ := by
    rw [field]; apply le_antisymm
    · apply adjoin_le_iff.mpr; rw [Set.singleton_subset_iff]
      have hmul : algebraMap F Ω (v:F)*(x:Ω) ∈ F⟮root i⟯ := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h <;> rw [h]
        · exact mem_adjoin_simple_self F _
        · exact neg_mem (mem_adjoin_simple_self F _)
      have h := div_mem hmul (F⟮root i⟯.algebraMap_mem (v:F))
      have nz : algebraMap F Ω (v:F) ≠ 0 := (_root_.map_ne_zero _).mpr v.ne_zero
      simpa [mul_div_cancel_left₀ _ nz] using h
    · apply adjoin_le_iff.mpr; rw [Set.singleton_subset_iff]
      have hmul := mul_mem (F⟮(x:Ω)⟯.algebraMap_mem (v:F)) (mem_adjoin_simple_self F (x:Ω))
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq.symm with h|h <;> rw [h]
      · exact hmul
      · exact neg_mem hmul
  fin_cases i
  · have H : E = ⊥ := by simpa [root] using same
    rw [H,IntermediateField.finrank_bot] at deg; contradiction
  · exact Or.inl same
  · exact Or.inr (Or.inl same)
  · exact Or.inr (Or.inr same)

omit [Algebra A Ω] [IsScalarTower A F Ω] in
private lemma octicLabel (r ζ : Ω) (hr : r ^ 2 = 2) (prim : IsPrimitiveRoot ζ 8) :
    F⟮ζ⟯ = F⟮r⟯ := by
  have hu : IsSquare (-2:A) := PadicInt.isSquare_of_isSquare_toZMod (by decide)
    (by norm_num [A,map_ofNat]; decide) (by norm_num [A,map_ofNat]; decide)
  obtain ⟨u,h⟩ := hu
  let c := algebraMap F Ω ((u:A):F)
  have hc : c ^ 2= -2 := by
    change (algebraMap F Ω ((algebraMap A F) u))^2= -2
    rw [←map_pow,←map_pow,sq,←h,map_neg,map_neg, map_ofNat (algebraMap A F) 2,
      map_ofNat (algebraMap F Ω) 2]
  have z0 : ζ ≠ 0 := prim.ne_zero (by decide)
  have z4 : ζ ^ 4= -1 :=
    ((sq_eq_one_iff.mp (by simpa [← pow_mul] using prim.pow_eq_one : (ζ ^ 4)^2 = 1))).resolve_left
    (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have plus : (ζ+ζ⁻¹)^2 = r ^ 2 := by rw [hr]; field_simp; linear_combination z4
  have minus : (ζ-ζ⁻¹)^2 = c ^ 2 := by rw [hc]; field_simp; linear_combination z4
  have m1 : ζ+ζ⁻¹ ∈ F⟮r⟯ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp plus with h|h <;> rw [h]
    · exact mem_adjoin_simple_self F _
    · exact neg_mem (mem_adjoin_simple_self F _)
  have m2 : ζ-ζ⁻¹ ∈ F⟮r⟯ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp minus with h|h <;> rw [h]
    · exact F⟮r⟯.algebraMap_mem _
    · exact neg_mem (F⟮r⟯.algebraMap_mem _)
  apply le_antisymm
  · apply adjoin_le_iff.mpr; rw [Set.singleton_subset_iff]
    have hh := div_mem (add_mem m1 m2) (show (2:Ω) ∈ F⟮r⟯ from ofNat_mem _ _)
    have charΩ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
    rwa [show ((ζ+ζ⁻¹)+(ζ-ζ⁻¹))/2 = ζ by ring] at hh
  · apply adjoin_le_iff.mpr; rw [Set.singleton_subset_iff]
    have H := add_mem (mem_adjoin_simple_self F ζ) (inv_mem (mem_adjoin_simple_self F ζ))
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp plus.symm with h|h <;> rw [h]
    · exact H
    · exact neg_mem H

private abbrev indexAtThree (E : IntermediateField F Ω) (e : ℕ) :=
  ∃ P : Ideal (integralClosure A E), P.IsMaximal ∧ P.ramificationIdx A = e ∧
    ∀ J : Ideal (integralClosure A E), J.IsMaximal → J = P

private lemma ramTable (E : IntermediateField F Ω) (deg : finrank F E = 2)
    (α : E) (d : ℕ) (hα : α ^ 2 = d) (D : d = 2 ∨ d = 3 ∨ d = 6) :
    indexAtThree E (if d = 2 then 1 else 2) := by
  classical
  let finE : FiniteDimensional F E := finite_of_finrank_pos (deg ▸ Nat.zero_lt_two)
  let B := integralClosure A E
  let dvr : IsDiscreteValuationRing B :=
    IsIntegralClosure.isDiscreteValuationRing_of_isAdicComplete A F E _
  let fracE : IsFractionRing B E := integralClosure.isFractionRing_of_finite_extension (A := A) F E
  let finB : Module.Finite A B := IsIntegralClosure.finite A F E B
  let faith : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr fun x y eq ↦ by
    apply IsFractionRing.injective A F; apply (algebraMap F E).injective
    rw [← IsScalarTower.algebraMap_apply A F E,← IsScalarTower.algebraMap_apply A F E]
    exact congrArg Subtype.val eq
  let tors : Module.IsTorsionFree A B := Module.isTorsionFree_iff_faithfulSMul.mpr faith
  let lcl : IsLocalHom (algebraMap A B) := Algebra.IsIntegral.isLocalHom _ _
  let q := maximalIdeal B
  let e := q.ramificationIdx A
  let f := finrank (ResidueField A) (ResidueField B)
  have EF : 2 = e*f :=
    deg ▸ IsDiscreteValuationRing.finrank_eq_ramificationIdx_mul_finrank_residueField
    (A := A) (B := B) (K := F) (L := E)
  have pair : e = 1 ∧ f = 2 ∨ e = 2 ∧ f = 1 := by
    have he : e ∣ 2 := ⟨f,EF⟩
    rcases (Nat.dvd_prime Nat.prime_two).mp he with H|H
    · exact Or.inl ⟨H,by rw [H,one_mul] at EF; omega⟩
    · exact Or.inr ⟨H,by rw [H] at EF; omega⟩
  have hi : IsIntegral A α := ⟨X ^ 2-C (d:A),monic_X_pow_sub_C _ (by decide),by simp [hα]⟩
  let b : B := ⟨α,hi⟩
  have b2 : b ^ 2 = d := Subtype.ext hα
  refine ⟨q,IsLocalRing.maximalIdeal.isMaximal _,?_,fun J H ↦ IsLocalRing.eq_maximalIdeal H⟩
  change e= _
  rcases D with rfl|D
  · simp only [reduceIte]
    by_contra h
    have f1 : f = 1 := (pair.resolve_left (by tauto)).2
    obtain ⟨x,hx⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp f1).2 (residue B b)
    have hx2 : x ^ 2 = 2 := (algebraMap (ResidueField A) (ResidueField B)).injective (by
      rw [map_pow,hx,←map_pow,b2]; norm_num [map_ofNat])
    have hbad : ∃ x : ZMod 3, x ^ 2 = 2 := ⟨PadicInt.residueField x,by rw [←map_pow,hx2,map_ofNat]⟩
    exact (by decide : ¬ ∃ x : ZMod 3, x ^ 2 = 2) hbad
  · have nd : d≠2 := by omega
    rw [ite_eq_right nd]; by_contra hn
    have e1 : e = 1 := (pair.resolve_right (by tauto)).1
    have A3 : addVal A (3:A) = 1 := addVal_uniformizer PadicInt.irreducible_p
    have A2 : addVal A (2:A) = 0 := addVal_eq_zero_iff.mpr (PadicInt.isUnit_iff.mpr
      ((PadicInt.norm_natCast_eq_one_iff (n:=2)).mpr (by decide)))
    have Av : addVal A (d:A) = 1 := by
      rcases D with rfl|rfl
      · exact A3
      · change addVal A (6:A) = 1
        rw [show (6:A) = 2*3 by norm_num,addVal_mul,A2,A3,zero_add]
    have V := IsDiscreteValuationRing.addVal_algebraMap_eq_ramificationIdx_mul (B:=B) (d:A)
    have vv : addVal B (b ^ 2) = 1 := by
      simpa [b2,map_natCast,Av,show q.ramificationIdx A = 1 from e1,q] using V
    rw [addVal_pow] at vv
    have bad := congrArg ENat.toNat vv
    rw [nsmul_eq_mul] at bad; change ((2:ℕ∞) * addVal B b).toNat = 1 at bad
    rw [ENat.toNat_mul] at bad; change 2*(addVal B b).toNat = 1 at bad; omega

end

/-- **The three quadratic subfields of the 3-adic closure and their ramification.**
The radicals of 2, 3 and 6 give pairwise distinct quadratic fields and exhaust them.
The first is generated by any primitive eighth root. The unique maximal ideals of
the three integral closures have ramification indices 1, 2 and 2, respectively.

Source: Andrew V. Sutherland, MIT 18.785 *Number Theory I*, Fall 2021, Lecture 11,
Example 11.6, p. 2, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes11.pdf>. -/
public theorem three_adic_quadratic_subfields_and_their_ramification
    {Ω : Type} [Field Ω] [Algebra ℚ_[3] Ω] [Algebra ℤ_[3] Ω] [IsScalarTower ℤ_[3] ℚ_[3] Ω]
    (r s t ζ : Ω) (hr : r ^ 2 = 2) (hs : s ^ 2 = 3) (ht : t ^ 2 = 6)
    (prim : IsPrimitiveRoot ζ 8) :
    let E := ℚ_[3]⟮r⟯
    let S := ℚ_[3]⟮s⟯
    let T := ℚ_[3]⟮t⟯
    let idx (U : IntermediateField ℚ_[3] Ω) (n : ℕ) :=
      ∃ P : Ideal (integralClosure ℤ_[3] U), P.IsMaximal ∧ P.ramificationIdx ℤ_[3] = n ∧
        ∀ J : Ideal (integralClosure ℤ_[3] U), J.IsMaximal → J = P
    E ≠ S ∧ E ≠ T ∧ S ≠ T ∧ ℚ_[3]⟮ζ⟯ = E ∧ idx E 1 ∧ idx S 2 ∧ idx T 2 ∧
      ∀ U : IntermediateField ℚ_[3] Ω, finrank ℚ_[3] U = 2 ↔ U = E ∨ U = S ∨ U = T := by
  have charΩ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[3] Ω).injective
  intro E S T idx
  obtain ⟨n₂,n₃,n₆⟩ := threeNonsquares
  have dE := rootDegree (d := (2:F)) (r := r) (by simpa only [map_ofNat] using hr) n₂
  have dS := rootDegree (d := (3:F)) (r := s) (by simpa only [map_ofNat] using hs) n₃
  have dT := rootDegree (d := (6:F)) (r := t) (by simpa only [map_ofNat] using ht) n₆
  have eE : idx E 1 := ramTable E dE (AdjoinSimple.gen F r) 2
    (Subtype.ext (by change r ^ 2 = ((2:ℕ):Ω); exact hr))
    (Or.inl rfl)
  have eS : idx S 2 := ramTable S dS (AdjoinSimple.gen F s) 3
    (Subtype.ext (by change s ^ 2 = ((3:ℕ):Ω); exact hs))
    (Or.inr (Or.inl rfl))
  have eT : idx T 2 := ramTable T dT (AdjoinSimple.gen F t) 6
    (Subtype.ext (by change t ^ 2 = ((6:ℕ):Ω); exact ht))
    (Or.inr (Or.inr rfl))
  have ne {V : IntermediateField F Ω} (ev : idx V 2) : E≠V := by
    rintro rfl; obtain ⟨P,_,p,all⟩ := eE; obtain ⟨J,hJ,j,_⟩ := ev
    rw [all _ hJ,p] at j; contradiction
  have eNs := ne eS
  have sNt : S ≠ T := by
    intro eq
    have st : t ∈ S := eq ▸ mem_adjoin_simple_self F t
    have nz : s ≠ 0 := by rintro rfl; norm_num at hs
    have eq₂ : (t/s)^2 = r ^ 2 := by rw [div_pow,ht,hs,hr]; norm_num
    have rr : r ∈ S := by
      have ts := div_mem st (mem_adjoin_simple_self F s)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq₂.symm with h|h <;> rw [h]
      · exact ts
      · exact neg_mem ts
    have le : E ≤ S := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr rr)
    have fs : FiniteDimensional F S := finite_of_finrank_pos (dS ▸ Nat.zero_lt_two)
    exact eNs (IntermediateField.eq_of_le_of_finrank_le le (dS.le.trans dE.ge))
  refine ⟨eNs,ne eT,sNt,octicLabel r ζ hr prim,eE,eS,eT,fun U ↦ ⟨quadExhaust r s t hr hs ht U,?_⟩⟩
  rintro (rfl|rfl|rfl) <;> assumption

end
end MathlibExt.NumberTheory
