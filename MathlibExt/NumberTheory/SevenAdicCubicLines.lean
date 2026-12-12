/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.FieldTheory.KummerExtension
public import MathlibExt.FieldTheory.KummerCorrespondence
public import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.Tactic

namespace MetaMathlibExt
namespace CubicSevenLines
open Polynomial IntermediateField
private instance primeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev F := ℚ_[7]
private abbrev O := ℤ_[7]
private abbrev L := AlgebraicClosure F
private abbrev D := Multiplicative (ZMod 3) × Multiplicative (ZMod 3)
private noncomputable abbrev π : Fˣ := Units.mk0 7 (by norm_num)
private noncomputable abbrev ε : Fˣ := Units.mk0 2 (by norm_num)
private noncomputable abbrev cubes := (powMonoidHom 3 : Fˣ →* Fˣ).range
private noncomputable def part (a : Fˣ) : Oˣ := PadicInt.mkUnits (u := (a : F) * (7 : F) ^
    (-(a : F).valuation)) (by
  rw [norm_mul, norm_zpow, Padic.norm_eq_zpow_neg_valuation a.ne_zero, show ‖(7 : F)‖ = (7
      : ℝ)⁻¹ from Padic.norm_p, inv_zpow]
  norm_num only [Nat.cast_ofNat]; exact mul_inv_cancel₀ (by positivity))
private lemma part_val (a : Fˣ) : (((part a : Oˣ) : O) : F) = (a : F) * (7 : F) ^ (-(a :
    F).valuation) := rfl
private noncomputable def normPart : Fˣ →* Oˣ where
  toFun := part
  map_one' := by apply Units.ext; apply PadicInt.ext; simp [part_val]
  map_mul' := by
    intro a b; apply Units.ext; apply PadicInt.ext
    change (((part (a * b) : O) : F)) = (((part a : O) : F)) * (((part b : O) : F))
    simp only [part_val, Units.val_mul, Padic.valuation_mul a.ne_zero b.ne_zero, neg_add,
        zpow_add₀ (by norm_num : (7 : F) ≠ 0)]
    ring
private def expo : ZMod 7 → ZMod 3 := ![0, 0, 1, 2, 2, 1, 0]
private def logMod : (ZMod 7)ˣ →* Multiplicative (ZMod 3) where
  toFun := fun x => Multiplicative.ofAdd (expo x)
  map_one' := rfl
  map_mul' := by decide
private noncomputable def coord : Fˣ →* D where
  toFun := fun x => (Multiplicative.ofAdd (((x : F).valuation : ℤ) : ZMod 3),
    logMod ((Units.map PadicInt.toZMod.toMonoidHom) (normPart x)))
  map_one' := by simp
  map_mul' := by intro x y; apply Prod.ext
                 · change (((((x * y : Fˣ) : F)).valuation : ℤ) : ZMod 3) = _
                   rw [Units.val_mul, Padic.valuation_mul x.ne_zero y.ne_zero, Int.cast_add]
                   rfl
                 · exact map_mul (logMod.comp ((Units.map PadicInt.toZMod.toMonoidHom).comp
                     normPart)) _ _
private lemma small {x : O} : ‖x‖<1 ↔ PadicInt.toZMod x = 0 := by
  rw [←PadicInt.mem_nonunits, ←IsLocalRing.mem_maximalIdeal, ←PadicInt.ker_toZMod, RingHom.mem_ker]
private lemma liftCube (a : O) (c : ZMod 7) (hc : c ≠ 0) (h : c ^ 3 = PadicInt.toZMod a) :
    ∃ z : O, z ^ 3 = a ∧ PadicInt.toZMod z = c := by
  let y : O := c.val
  have hy : PadicInt.toZMod y = c := by simp [y]
  let f : O[X] := X ^ 3 - C a
  have rd : PadicInt.toZMod (f.derivative.aeval y) ≠ 0 := by
    suffices h3 : PadicInt.toZMod (2 : O) + 1 ≠ 0 by simpa [f, hy, hc] using h3
    rw [map_ofNat]; decide
  have hd : ‖f.derivative.aeval y‖ = 1 := le_antisymm (PadicInt.norm_le_one _) (not_lt.mp
      (fun e => rd (small.mp e)))
  have he : ‖f.aeval y‖ < ‖f.derivative.aeval y‖ ^ 2 := by
    rw [hd, one_pow, small]; simp [f, hy, h]
  obtain ⟨z, hz, near, _, _⟩ := hensels_lemma he
  rw [hd, small, map_sub, sub_eq_zero, hy] at near
  exact ⟨z, by simpa [f, sub_eq_zero] using hz, near⟩
private lemma rootUnity : ∃ w : F, IsPrimitiveRoot w 3 := by
  obtain ⟨z, hz, hr⟩ := liftCube 1 2 (by decide) (by rw [map_one]; decide)
  refine ⟨z, (IsPrimitiveRoot.iff_def _ _).mpr ⟨?_, ?_⟩⟩
  · rw [←PadicInt.coe_pow, hz]; rfl
  · intro n hn
    have h0 : z ^ n = 1 := PadicInt.ext (by simpa only [PadicInt.coe_pow, PadicInt.coe_one]
        using hn)
    have hh := congrArg PadicInt.toZMod h0; rw [map_pow, hr, map_one] at hh
    have ord : orderOf (2 : ZMod 7) = 3 := orderOf_eq_prime (by decide) (by decide)
    exact ord ▸ orderOf_dvd_of_pow_eq_one hh
private lemma kerCoord : coord.ker = cubes := by
  ext x; constructor
  · intro h
    change coord x = 1 at h
    have hv : (((x : F).valuation : ℤ) : ZMod 3) = 0 := congrArg (fun d : D => d.1.toAdd) h
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hv
    let u := part x
    have cu : expo (PadicInt.toZMod (u : O)) = 0 := congrArg (fun d : D => d.2.toAdd) h
    have nu : PadicInt.toZMod (u : O) ≠ 0 := (u.isUnit.map PadicInt.toZMod).ne_zero
    obtain ⟨c, nc, ec⟩ := (by decide : ∀ t : ZMod 7, t ≠ 0 → expo t = 0 → ∃ c : ZMod 7, c ≠
        0 ∧ c ^ 3 = t) _ nu cu
    obtain ⟨z, hz, _⟩ := liftCube (u : O) c nc ec
    have zn : z ≠ 0 := by intro e; rw [e, zero_pow (by decide)] at hz; exact u.ne_zero hz.symm
    let y := Units.mk0 ((z : F) * (7 : F) ^ k) (mul_ne_zero (PadicInt.coe_ne_zero.mpr zn)
        (zpow_ne_zero _ (by norm_num)))
    refine ⟨y, Units.ext ?_⟩
    change ((z : F) * (7 : F) ^ k) ^ 3 = (x : F)
    have e : (z : F) ^ 3 = (x : F) * (7 : F) ^ (-(x : F).valuation) := by
      rw [←part_val, ←PadicInt.coe_pow]; exact congrArg (fun t : O => (t : F)) hz
    rw [mul_pow, e, hk, ←zpow_natCast ((7 : F) ^ k) 3, ←zpow_mul, mul_assoc, ←zpow_add₀ (by
        norm_num : (7 : F) ≠ 0)]
    norm_num only [Nat.cast_ofNat]
    rw [show -(3 * k) + k * (3 : ℤ) = 0 by ring, zpow_zero, mul_one]
  · rintro ⟨y, rfl⟩; change coord (y ^ 3) = 1; rw [map_pow]
    exact (by decide : ∀ z : D, z ^ 3 = 1) _
private lemma basisCoord : coord π = (Multiplicative.ofAdd 1, 1) ∧ coord ε = (1,
    Multiplicative.ofAdd 1) := by
  have v7 : ((π : F)).valuation = 1 := Padic.valuation_p
  have v2 : ((ε : F)).valuation = 0 := by
    change Padic.valuation (2 : F) = _
    rw [show (2 : F) = (2 : ℕ) by norm_num, Padic.valuation_natCast,
        multiplicity_eq_zero_of_not_dvd (by decide : ¬7 ∣ 2)]
    rfl
  have u7 : (part π : O) = 1 := by
    apply PadicInt.ext; rw [part_val, v7]; change (7 : F) * 7 ^ (-1 : ℤ) = 1; norm_num
  have u2 : (part ε : O) = 2 := by apply PadicInt.ext; rw [part_val, v2]; simp; rfl
  constructor <;> apply Prod.ext
  · change (((π : F).valuation) : ZMod 3) = 1; rw [v7]; rfl
  · change expo (PadicInt.toZMod (part π : O)) = 0; rw [u7, map_one]; rfl
  · change (((ε : F).valuation) : ZMod 3) = 0; rw [v2, Int.cast_zero]
  · change expo (PadicInt.toZMod (part ε : O)) = 1; rw [u2, map_ofNat]; rfl
private lemma onto : Function.Surjective coord := by
  intro z; refine ⟨π ^ z.1.toAdd.val * ε ^ z.2.toAdd.val, ?_⟩
  rw [map_mul, map_pow, map_pow, basisCoord.1, basisCoord.2]; exact (by decide : ∀ z : D,
    ((Multiplicative.ofAdd 1, 1) : D) ^ z.1.toAdd.val * (1, Multiplicative.ofAdd 1) ^
        z.2.toAdd.val = z) z

private instance primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
private def direction : Fin 4 → D := ![(1, Multiplicative.ofAdd 1), (Multiplicative.ofAdd 1, 1),
  (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1), (Multiplicative.ofAdd 1,
      Multiplicative.ofAdd 2)]
private noncomputable def rad : Fin 4 → Fˣ := ![ε, π, π * ε, π * ε ^ 2]
private lemma radCoord (i : Fin 4) : coord (rad i) = direction i := by
  fin_cases i <;> simp [rad, direction, map_mul, map_pow, basisCoord.1, basisCoord.2]; rfl
private lemma radValue (i : Fin 4) : (rad i : F) = (![2, 7, 14, 28] i : ℕ) := by
  fin_cases i <;> norm_num [rad, π, ε]
private def onLine (i : Fin 4) (x : D) := x = 1 ∨ x = direction i ∨ x = direction i ^ 2
private instance decLine (i : Fin 4) (x : D) : Decidable (onLine i x) := by
  unfold onLine; infer_instance
private def line (i : Fin 4) : Subgroup D where
  carrier := {x | onLine i x}
  one_mem' := Or.inl rfl
  mul_mem' := (by decide : ∀ i : Fin 4, ∀ x y : D, onLine i x → onLine i y → onLine i (x * y)) i _ _
  inv_mem' := (by decide : ∀ i : Fin 4, ∀ x : D, onLine i x → onLine i x⁻¹) i _
private lemma lineCard (i : Fin 4) : Nat.card (line i) = 3 := by
  change Nat.card {x : D // onLine i x} = 3
  rw [Nat.card_eq_fintype_card]
  exact (by decide : ∀ i, Fintype.card {x : D // onLine i x} = 3) i
private lemma lineInj : Function.Injective line := by
  intro i j e; have h : direction i ∈ line j := e ▸ Or.inr (Or.inl rfl)
  exact (by decide : ∀ i j : Fin 4, onLine j (direction i) → i = j) i j h
private lemma allLines (H : Subgroup D) (h : Nat.card H = 3) : ∃ i, H = line i := by
  have nt : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by rw [h]; decide)
  obtain ⟨d, hd⟩ := exists_ne (1 : H)
  obtain ⟨i, hi⟩ := (by decide : ∀ x : D, x ≠ 1 → ∃ i : Fin 4, ∀ z, onLine i z → z = 1 ∨ z
      = x ∨ z = x ^ 2)
    (d : D) (fun eq => hd (Subtype.ext eq))
  refine ⟨i, (Subgroup.eq_of_le_of_card_ge ?_ (by rw [h, lineCard])).symm⟩
  intro z hz; rcases hi z hz with rfl|rfl|rfl
  · exact H.one_mem
  · exact d.property
  · exact H.pow_mem d.property _
private noncomputable abbrev radGroup (E : IntermediateField F L) : Subgroup Fˣ :=
  (powMonoidHom 3 : Eˣ →* Eˣ).range.comap (Units.map (algebraMap F E))
private abbrev Exts := {E : IntermediateField F L // FiniteDimensional F E ∧ IsGalois F E ∧
  IsMulCommutative (E ≃ₐ[F] E) ∧ Monoid.exponent (E ≃ₐ[F] E) ∣ 3}
private abbrev Subs := {B : Subgroup Fˣ // cubes ≤ B ∧ Finite (B ⧸ cubes.subgroupOf B)}
private lemma indices (B : Subgroup Fˣ) : cubes.relIndex B = Nat.card (B.map coord) := by
  rw [←kerCoord, Subgroup.relIndex_ker]
private noncomputable def preline (i : Fin 4) : Subs := by
  let B := (line i).comap coord
  have eq : cubes.relIndex B = 3 := by
    rw [indices, Subgroup.map_comap_eq_self_of_surjective onto, lineCard]
  exact ⟨B, kerCoord ▸ Subgroup.ker_le_comap coord _, Nat.finite_of_card_ne_zero
      (eq.trans_ne (by decide))⟩
private lemma prelineInj : Function.Injective preline := by
  intro i j e; apply lineInj; apply Subgroup.comap_injective onto; exact congrArg Subtype.val e
private lemma nc (i : Fin 4) (a : F) : a ^ 3 ≠ (rad i : F) := by
  intro eq; have a0 : a ≠ 0 := by
    intro h; rw [h, zero_pow (by decide)] at eq; exact (rad i).ne_zero eq.symm
  have cm : rad i ∈ cubes := ⟨Units.mk0 a a0, Units.ext eq⟩
  rw [←kerCoord] at cm; change coord (rad i) = 1 at cm; rw [radCoord] at cm
  exact (by decide : ∀ i, direction i ≠ 1) i cm
private lemma classify : ∃ (x : Fin 4 → L),
    (∀ i, x i ^ 3 = algebraMap F L (rad i : F)) ∧
    Function.Injective (fun i => adjoin F ({x i} : Set L)) ∧
    ∀ E : IntermediateField F L, (∃ i, E = adjoin F ({x i} : Set L)) ↔
      Module.finrank F E = 3 ∧ IsGalois F E ∧ IsCyclic (E ≃ₐ[F] E) := by
  classical
  obtain ⟨w, hw⟩ := rootUnity
  obtain ⟨e, frame, _, dim⟩ := kummerCorrespondence (by decide : 0 < 3) hw
  let E (i : Fin 4) : Exts := e.symm (preline i)
  have grp (i : Fin 4) : radGroup (E i).val = (line i).comap coord := (frame (E
      i)).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
  have deg (i : Fin 4) : Module.finrank F (E i).val = 3 := by
    have h := (dim (E i)).1
    change Module.finrank F (E i).val = cubes.relIndex (radGroup (E i).val) at h
    rw [h, grp, indices, Subgroup.map_comap_eq_self_of_surjective onto, lineCard]
  have has (i : Fin 4) : ∃ u : (E i).valˣ, u ^ 3 = Units.map (algebraMap F (E i).val) (rad i) := by
    change rad i ∈ radGroup _
    rw [grp]
    change onLine i (coord (rad i))
    rw [radCoord]
    exact Or.inr (Or.inl rfl)
  choose u hu using has
  let x (i : Fin 4) : L := ((u i : (E i).val) : L)
  have powX (i : Fin 4) : (x i) ^ 3 = algebraMap F L (rad i : F) := congrArg (fun v : (E
      i).valˣ => ((v : (E i).val) : L)) (hu i)
  have gen (i : Fin 4) : adjoin F ({x i} : Set L) = (E i).val := by
    have root : aeval (x i) (X ^ 3 - C (rad i : F)) = 0 := by simp [powX]
    have mon := monic_X_pow_sub_C (rad i : F) (by decide : 3 ≠ 0)
    have mi := minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_C_of_prime (by
        decide : Nat.Prime 3) (nc i)) root mon
    have de := adjoin.finrank (show IsIntegral F (x i) from ⟨_, mon, root⟩)
    rw [←mi, natDegree_X_pow_sub_C] at de
    have fin := (E i).property.1
    exact eq_of_le_of_finrank_eq (adjoin_simple_le_iff.mpr (u i : (E i).val).property)
        (de.trans (deg i).symm)
  refine ⟨x, powX, ?_, ?_⟩
  · intro i j eq
    apply prelineInj
    apply e.symm.injective
    apply Subtype.ext
    simpa only [gen] using eq
  · intro K; constructor
    · rintro ⟨i, rfl⟩; rw [gen]; have fdi := (E i).property.1; have ga := (E i).property.2.1
      exact ⟨deg i, ga, isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank F (E
          i).val).trans (deg i))⟩
    · rintro ⟨d, hg, hc⟩
      have fd : FiniteDimensional F K := FiniteDimensional.of_finrank_pos (d ▸ (by decide : 0 < 3))
      have car := (IsGalois.card_aut_eq_finrank F K).trans d
      let k : Exts := ⟨K, fd, hg, hc.isMulCommutative, by rw [←car]; exact
          Group.exponent_dvd_nat_card⟩
      have dk := (dim k).1; change Module.finrank F K = cubes.relIndex (radGroup K) at dk
      have ek : (e k).val = radGroup K := frame _
      have ch : Nat.card ((e k).val.map coord) = 3 := by rw [ek, ←indices, ←dk, d]
      obtain ⟨i, hi⟩ := allLines _ ch
      have bk : e k = preline i := by
        apply Subtype.ext; change (e k).val = (line i).comap coord
        rw [←hi, Subgroup.comap_map_eq_self (kerCoord ▸ (e k).property.1)]
      exact ⟨i, (congrArg Subtype.val (e.symm_apply_apply k)).symm.trans ((congrArg (fun b
          : Subs => (e.symm b).val) bk).trans (gen i).symm)⟩

private abbrev valO (i : Fin 4) : ℕ := ![2, 7, 14, 28] i
private lemma ramData (E : IntermediateField F L) (i : Fin 4) (x : E)
    (hx : x ^ 3 = (valO i : ℕ)) (deg : Module.finrank F E = 3) :
    let A := integralClosure O E
    let P := IsLocalRing.maximalIdeal O
    (P.primesOver A).ncard = 1 ∧ ∀ Q ∈ P.primesOver A,
      Q.ramificationIdx O = (if i = 0 then 1 else 3) ∧ Q.inertiaDeg O = (if i = 0 then 3
          else 1) := by
  classical
  let A := integralClosure O E
  let P := IsLocalRing.maximalIdeal O
  have fd : FiniteDimensional F E := FiniteDimensional.of_finrank_pos (by rw [deg]; decide)
  have tf : Module.IsTorsionFree O E := Module.IsTorsionFree.trans_faithfulSMul O F E
  let ded : IsDedekindDomain A := IsIntegralClosure.isDedekindDomain O F E A
  let fa : Module.Finite O A := IsIntegralClosure.finite O F E A
  let free : Module.Free O A := IsIntegralClosure.module_free O F E A
  have rk : Module.finrank O A = 3 := (IsIntegralClosure.rank O F E A).trans deg
  have intX : IsIntegral O x := ⟨X ^ 3 - C (valO i : O), monic_X_pow_sub_C _ (by decide),
      by simp [hx]⟩
  let t : A := ⟨x, intX⟩
  have t3 : t ^ 3 = (valO i : ℕ) := Subtype.ext hx
  have hP : P ≠ ⊥ := by
    rw [show P = Ideal.span {(7 : O)} from PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.span_singleton_eq_bot.not.mpr (by norm_num)
  have hP0 : P.map (algebraMap O A) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hP
  let fin : Fintype (P.primesOver A) := (Algebra.QuasiFinite.finite_primesOver P).fintype
  have sum := Ideal.sum_ramification_inertia_eq_finrank P A; rw [rk] at sum
  have weights (Q : P.primesOver A) :
      Q.val.ramificationIdx O = (if i = 0 then 1 else 3) ∧ Q.val.inertiaDeg O = (if i = 0
          then 3 else 1) := by
    have pq : Q.val.IsPrime := Q.property.1
    have liesQ : Q.val.LiesOver P := Q.property.2
    have q0 := Ideal.ne_bot_of_mem_primesOver hP Q.property
    have e0 := Ideal.ramificationIdx_pos O Q.val
    have f0 := Ideal.inertiaDeg_pos Q.val O
    have le : Q.val.ramificationIdx O * Q.val.inertiaDeg O ≤ 3 := by
      rw [←sum]
      exact Finset.single_le_sum (f := fun q : P.primesOver A => q.val.ramificationIdx O *
          q.val.inertiaDeg O) (fun _ _ => Nat.zero_le _) (Finset.mem_univ Q)
    by_cases h : i = 0
    · subst i; simp only [ite_true]; have qm : Q.val.IsMaximal := pq.isMaximal q0
      let fs : Field (O ⧸ P) := Ideal.Quotient.field P
      let ft : Field (A ⧸ Q.val) := Ideal.Quotient.field Q.val
      let v := Ideal.Quotient.mk Q.val t
      have v3 : v ^ 3 = 2 := by
        rw [←map_pow, t3]; change Ideal.Quotient.mk Q.val (2 : A) = 2; rw [map_ofNat]
      have ncu (a : O ⧸ P) : a ^ 3 ≠ 2 := by
        intro eq
        let hm : O ⧸ P →+* ZMod 7 := Ideal.Quotient.lift P PadicInt.toZMod (by
          intro a ha
          change a ∈ RingHom.ker PadicInt.toZMod
          rw [PadicInt.ker_toZMod]
          exact ha)
        apply (by decide : ∀ a : ZMod 7, a ^ 3 ≠ 2) (hm a)
        simpa only [map_pow, map_ofNat] using congrArg hm eq
      have mi := minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_C_of_prime (by
          decide : Nat.Prime 3) ncu)
        (show aeval v (X ^ 3 - C (2 : O ⧸ P)) = 0 by simp [v3, map_ofNat])
            (monic_X_pow_sub_C _ (by decide : 3 ≠ 0))
      have dimRes := Ideal.inertiaDeg_eq_of_isMaximal P Q.val
      let finiteRes : FiniteDimensional (O ⧸ P) (A ⧸ Q.val) :=
          FiniteDimensional.of_finrank_pos (dimRes ▸ f0)
      have upper := minpoly.natDegree_le (A := O ⧸ P) v
      rw [←mi, natDegree_X_pow_sub_C] at upper
      have ff : 3 ≤ Q.val.inertiaDeg O := by
        rw [dimRes]; exact upper
      constructor <;> nlinarith only [le, e0, f0, ff]
    · simp only [h, ite_false]
      have u2 : IsUnit (2 : A) := by
        have hu : IsUnit (2 : O) := by
          apply of_not_not; intro hn; have eq := small.mp (PadicInt.not_isUnit_iff.mp hn)
          rw [map_ofNat] at eq; exact (by decide : (2 : ZMod 7) ≠ 0) eq
        simpa only [map_ofNat] using hu.map (algebraMap O A)
      have sp : Ideal.span ({(valO i : A)} : Set A) = Ideal.span {(7 : A)} := by
        fin_cases i
        · exact (h rfl).elim
        · rfl
        · change Ideal.span {(14 : A)} = _
          rw [show (14 : A) = 7 * 2 by norm_num, Ideal.span_singleton_mul_right_unit u2]
        · change Ideal.span {(28 : A)} = _
          rw [show (28 : A) = 7 * 2 ^ 2 by norm_num, Ideal.span_singleton_mul_right_unit (u2.pow 2)]
      have piDE : P.map (algebraMap O A) = (Ideal.span {t}) ^ 3 := by
        rw [show P = Ideal.span {(7 : O)} from PadicInt.maximalIdeal_eq_span_p,
            Ideal.map_span, Set.image_singleton, map_ofNat,
          Ideal.span_singleton_pow, t3, sp]
      have dd : 3 ∣ Q.val.ramificationIdx O := by
        rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity P Q.val hP0, piDE,
            multiplicity_pow (Ideal.prime_of_isPrime q0 pq)]
        exact dvd_mul_right _ _
      have hh := Nat.le_of_dvd e0 dd
      constructor <;> nlinarith only [le, e0, f0, hh]
  have eqn (Q : P.primesOver A) : Q.val.ramificationIdx O * Q.val.inertiaDeg O = 3 := by
    rw [(weights Q).1, (weights Q).2]; split_ifs <;> decide
  have ca : Fintype.card (P.primesOver A) * 3 = 3 := by
    calc _ = ∑ _ : P.primesOver A, 3 := by simp
         _ = _ := (Finset.sum_congr rfl fun q _ => (eqn q).symm).trans sum
  refine ⟨?_, fun Q hQ => weights ⟨Q, hQ⟩⟩
  change Nat.card (P.primesOver A) = 1; rw [Nat.card_eq_fintype_card]; omega
end CubicSevenLines
open CubicSevenLines Polynomial IntermediateField

/-- **The four cyclic cubic extensions of the seven-adic field.**
Inside an algebraic closure of $\mathbb Q_7$, the cyclic cubic fields are generated by cube
roots of $2,7,14,28$. These four fields are distinct. The first has ramification index one
and residue degree three; each of the others has ramification index three and residue degree
one. There is exactly one prime above seven in each integral closure.

The cube classes have two coordinates modulo three: the valuation, and the class of the
remaining unit modulo the nonzero cubes $1,-1$ of the residue field. The classes of seven
and two give the respective coordinate generators. The four fields correspond to the four
lines in this two-dimensional space.

Source: the classification is posed as an exercise in Paul Garrett, *A Hodge-podge of Exercises*,
exercise 24, p. 3, <https://www-users.cse.umn.edu/~garrett/m/number_theory/exer.pdf#page=3>.
The representatives, cube-class coordinates and ramification are derived here. -/
public theorem the_four_cyclic_cubic_extensions_of_the_seven_adic_field :
    letI prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
    let K := ℚ_[7]
    let Ω := AlgebraicClosure K
    let V := Multiplicative (ZMod 3) × Multiplicative (ZMod 3)
    (∃ c : Kˣ →* V, Function.Surjective c ∧ c.ker = (powMonoidHom 3 : Kˣ →* Kˣ).range ∧
      c (Units.mk0 7 (by norm_num)) = (Multiplicative.ofAdd 1, 1) ∧
      c (Units.mk0 2 (by norm_num)) = (1, Multiplicative.ofAdd 1) ∧
      ∀ a : Kˣ, (c a).1.toAdd = ((a : K).valuation : ZMod 3) ∧
        ∃ u : ℤ_[7]ˣ, ((u : ℤ_[7]) : K) = (a : K) * 7 ^ (-(a : K).valuation) ∧
          (c a).2.toAdd = (![0, 0, 1, 2, 2, 1, 0] (PadicInt.toZMod (u : ℤ_[7])) : ZMod 3)) ∧
    ∃ x : Fin 4 → Ω,
      (∀ i, x i ^ 3 = (![2, 7, 14, 28] i : ℕ)) ∧
      let fields (i : Fin 4) := adjoin K ({x i} : Set Ω)
      Function.Injective fields ∧
      (∀ E : IntermediateField K Ω, (∃ i, E = fields i) ↔
        Module.finrank K E = 3 ∧ IsGalois K E ∧ IsCyclic (E ≃ₐ[K] E)) ∧
      ∀ i : Fin 4, let A := integralClosure ℤ_[7] (fields i)
        let P := IsLocalRing.maximalIdeal ℤ_[7]
        (P.primesOver A).ncard = 1 ∧ ∀ Q ∈ P.primesOver A,
          Q.ramificationIdx ℤ_[7] = (if i = 0 then 1 else 3) ∧
          Q.inertiaDeg ℤ_[7] = (if i = 0 then 3 else 1) := by
  constructor
  · exact ⟨coord, onto, kerCoord, basisCoord.1, basisCoord.2, fun a => ⟨rfl, part a,
      part_val a, rfl⟩⟩
  · obtain ⟨x, powX, inj, all⟩ := classify
    have equation (i : Fin 4) : x i ^ 3 = (valO i : ℕ) := by rw [powX, radValue, map_natCast]
    refine ⟨x, equation, inj, all, ?_⟩
    intro i; let E := adjoin F ({x i} : Set L)
    let y : E := ⟨x i, mem_adjoin_simple_self _ _⟩
    exact ramData E i y (Subtype.ext (equation i)) (((all E).mp ⟨i, rfl⟩).1)
end MetaMathlibExt
