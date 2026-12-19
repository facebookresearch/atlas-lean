/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Tactic

/-! # The two diagonal cubic fields of conductor ninety-one -/

namespace MetaMathlibExt
namespace DiagonalNinetyOne
open Module Polynomial NumberField IntermediateField IsCyclotomicExtension Finset
private abbrev L :=
  CyclotomicField 91 ℚ

private instance cyc91 : IsCyclotomicExtension { 91 } ℚ L := by
  let _ : NeZero ((91 : ℕ) : ℚ) := ⟨by norm_num⟩;
  exact CyclotomicField.isCyclotomicExtension 91 ℚ

private noncomputable abbrev η :=
  zeta 91 ℚ L

private lemma prim : IsPrimitiveRoot η 91 :=
  zeta_spec 91 ℚ L

private abbrev O :=
  𝓞 L

private noncomputable abbrev z : O :=
  prim.toInteger

private lemma Z : IsPrimitiveRoot z 91 :=
  prim.of_map_of_injective (f := algebraMap O L) Subtype.val_injective

private abbrev U :=
  (ZMod 91)ˣ

private noncomputable abbrev base (u : U) : O :=
  z ^ u.val.val

private noncomputable abbrev t7 : O :=
  z ^ 78

private noncomputable abbrev t13 : O :=
  z ^ 14

private lemma seven : IsPrimitiveRoot t7 7 := by
  have S := IsPrimitiveRoot.pow (by decide : 0 < 91) Z (by decide : 91 = 13 * 7);
  convert S.pow_of_coprime 6 (by decide) using 1; rw [← pow_mul]

private lemma thirteen : IsPrimitiveRoot t13 13 := by
  have S := IsPrimitiveRoot.pow (by decide : 0 < 91) Z (by decide : 91 = 7 * 13);
  convert S.pow_of_coprime 2 (by decide) using 1; rw [← pow_mul]

private lemma prodz : t7 * t13 = z := by
  change z ^ 78 * z ^ 14 = z;
  rw [← pow_add, show 78 + 14 = 91 + 1 by decide, pow_succ, Z.pow_eq_one, one_mul]

private lemma omit_zero {n : ℕ} {x : O} (X : IsPrimitiveRoot x (n + 1)) (N : 0 < n) :
    (∑ i : Fin n, x ^ (i.val + 1)) = -1 := by
  have G := X.geom_sum_eq_zero (by omega);
  rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ] at G;
  simpa using
    (show (∑ i : Fin n, x ^ (i.val + 1)) = -1 from by
      simpa [eq_neg_iff_add_eq_zero, add_comm] using G)

private noncomputable abbrev S :=
  Submodule.span ℤ (Set.range base)

private lemma base_mem (i : Fin 6) (j : Fin 12) : t7 ^ (i.val + 1) * t13 ^ (j.val + 1) ∈ S := by
  let q := 78 * (i.val + 1) + 14 * (j.val + 1);
  have C : q.Coprime 91 :=
    (by decide +kernel :
        ∀ i : Fin 6, ∀ j : Fin 12, (78 * (i.val + 1) + 14 * (j.val + 1)).Coprime 91)
      i j
  apply Submodule.subset_span; refine ⟨ZMod.unitOfCoprime q C, ?_⟩;
  change z ^ (q : ZMod 91).val = _; rw [ZMod.val_natCast, ← pow_eq_pow_mod q Z.pow_eq_one];
  dsimp only [t7, t13, q]; rw [pow_add, pow_mul, pow_mul]

private lemma all_mem (k : ℕ) : z ^ k ∈ S := by
  have B (i : Fin 6) : t7 ^ (i.val + 1) ∈ S := by
    have h :=
      S.sum_mem (t := univ) (f := fun j : Fin 12 ↦ t7 ^ (i.val + 1) * t13 ^ (j.val + 1))
        (fun j _ ↦ base_mem i j)
    rw [← Finset.mul_sum, omit_zero thirteen (by decide)] at h; simpa using h
  have J (i : Fin 6) (j : Fin 13) : t7 ^ (i.val + 1) * t13 ^ j.val ∈ S := by
    refine Fin.cases ?_ (fun a ↦ base_mem i a) j
    simpa using B i
  have A (i : Fin 7) (j : Fin 13) : t7 ^ i.val * t13 ^ j.val ∈ S := by
    refine Fin.cases ?_ (fun a ↦ J a j) i
    have H :=
      S.sum_mem (t := univ) (f := fun a : Fin 6 ↦ t7 ^ (a.val + 1) * t13 ^ j.val)
        (fun a _ ↦ J a j)
    rw [← Finset.sum_mul, omit_zero seven (by decide)] at H; simpa using H
  rw [← prodz, mul_pow, pow_eq_pow_mod k seven.pow_eq_one,
    pow_eq_pow_mod k thirteen.pow_eq_one];
  exact A ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩

private lemma spans : ⊤ ≤ S := by
  rw [← prim.integralPowerBasis.basis.span_eq];
  apply Submodule.span_le.mpr; rintro _ ⟨i, rfl⟩;
  rw [PowerBasis.basis_eq_pow, prim.integralPowerBasis_gen]; exact all_mem _

private noncomputable def basis : Module.Basis U ℤ O :=
  Module.Basis.mk
    (linearIndependent_of_top_le_span_of_card_eq_finrank spans
      (by
        rw [ZMod.card_units_eq_totient, prim.integralPowerBasis.finrank,
          prim.integralPowerBasis_dim]))
    spans

private lemma basis_apply (u : U) : basis u = base u :=
  Module.Basis.mk_apply _ _ _

private noncomputable abbrev α :=
  autEquivPow L (cyclotomic.irreducible_rat (by decide : 0 < 91))

private noncomputable abbrev τ (t : U) : L ≃ₐ[ℚ] L :=
  α.symm t

private noncomputable abbrev σ (t : U) : O →+* O :=
  RingOfIntegers.mapRingHom (τ t).toRingHom

private lemma sz (t : U) : σ t z = z ^ t.val.val :=
  Subtype.ext
    (autEquivPow_symm_apply_zeta L (cyclotomic.irreducible_rat (by decide : 0 < 91)) t)

private lemma act (t u : U) : σ t (base u) = base (t * u) := by
  change σ t (z ^ u.val.val) = _; rw [map_pow, sz, ← pow_mul, pow_eq_pow_mod _ Z.pow_eq_one];
  congr 1

private abbrev W :=
  U → ℤ

private noncomputable abbrev pack (v : W) : O :=
  basis.equivFun.symm v

private lemma pack_sum (v : W) : pack v = ∑ u : U, (v u : O) * base u := by
  simp only [pack, Basis.equivFun_symm_apply, basis_apply, zsmul_eq_mul]

private lemma shift (t : U) (v : W) : σ t (pack v) = pack (fun u ↦ v (t⁻¹ * u)) := by
  rw [pack_sum, pack_sum, map_sum]; simp only [map_mul, map_intCast, act];
  exact
    Finset.sum_bij' (fun u _ ↦ t * u) (fun u _ ↦ t⁻¹ * u) (by simp) (by simp) (by simp)
      (by simp) (by simp)

private abbrev C :=
  Multiplicative (ZMod 3)

private abbrev Q :=
  Multiplicative (ZMod 3 × ZMod 3)

private abbrev log7 (a : ℕ) : ZMod 3 :=
  (![0, 0, 2, 1, 1, 2, 0] : Fin 7 → ZMod 3) ⟨a % 7, Nat.mod_lt _ (by decide)⟩

private abbrev log13 (a : ℕ) : ZMod 3 :=
  (![0, 0, 1, 1, 2, 0, 2, 2, 0, 2, 1, 1, 0] : Fin 13 → ZMod 3)
    ⟨a % 13, Nat.mod_lt _ (by decide)⟩

private abbrev pairU (u : U) : Q :=
  Multiplicative.ofAdd (log7 u.val.val, log13 u.val.val)

private def rho : U →* Q where
  toFun := pairU
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

private lemma onto : Function.Surjective rho := by decide +kernel

private abbrev lin (i : Fin 4) (q : Q) : C :=
  Multiplicative.ofAdd
    ((![q.toAdd.1, q.toAdd.2, q.toAdd.1 + q.toAdd.2, q.toAdd.1 - q.toAdd.2] : Fin 4 → ZMod 3)
      i)

private def line (i : Fin 4) : Q →* C
    where
  toFun := lin i
  map_one' := (by decide +kernel : ∀ j : Fin 4, lin j 1 = 1) i
  map_mul' :=
    (by decide +kernel : ∀ j : Fin 4, ∀ a b : Q, lin j (a * b) = lin j a * lin j b) i

private lemma ontoLine (i : Fin 4) : Function.Surjective (line i) :=
  (by decide +kernel : ∀ j : Fin 4, Function.Surjective (line j)) i

private abbrev χ (i : Fin 4) : U →* C :=
  (line i).comp rho

private noncomputable abbrev π : (L ≃ₐ[ℚ] L) →* Q :=
  rho.comp α.toMonoidHom

private noncomputable abbrev ker (i : Fin 4) :=
  (line i).ker.comap π

private noncomputable abbrev fld (i : Fin 4) :=
  IntermediateField.fixedField (ker i)

private noncomputable abbrev compField :=
  IntermediateField.fixedField π.ker

private instance finite91 : FiniteDimensional ℚ L :=
  IsCyclotomicExtension.finiteDimensional { 91 } ℚ L

private instance galois91 : IsGalois ℚ L :=
  IsCyclotomicExtension.isGalois { 91 } ℚ L

private lemma ontoπ : Function.Surjective π :=
  onto.comp α.surjective

private lemma idx_fixed (H : Subgroup (L ≃ₐ[ℚ] L)) :
    Module.finrank ℚ (↥(IntermediateField.fixedField H)) = H.index := by
  have A := Module.finrank_mul_finrank ℚ (↥(IntermediateField.fixedField H)) L
  rw [IntermediateField.finrank_fixedField_eq_card, ← IsGalois.card_aut_eq_finrank ℚ L, ←
    H.card_mul_index] at A
  have P : 0 < Nat.card H := Nat.card_pos; rw [mul_comm] at A;
  exact Nat.eq_of_mul_eq_mul_left P A

private lemma cardC : Nat.card C = 3 := by change Nat.card (ZMod 3) = 3; exact Nat.card_zmod _

private lemma cardQ : Nat.card Q = 9 := by
  change Nat.card (ZMod 3 × ZMod 3) = 9;
  rw [Nat.card_prod, Nat.card_zmod]

private lemma rk (i : Fin 4) : Module.finrank ℚ (fld i) = 3 := by
  rw [fld, idx_fixed, ker,
    Subgroup.index_comap_of_surjective (H := (line i).ker) (f := π) ontoπ, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (ontoLine i), Nat.card_congr Subgroup.topEquiv.toEquiv, cardC]

private lemma rkc : Module.finrank ℚ compField = 9 := by
  rw [compField, idx_fixed, Subgroup.index_ker, MonoidHom.range_eq_top.mpr ontoπ,
    Nat.card_congr Subgroup.topEquiv.toEquiv, cardQ]

private lemma comp_eq : fld 0 ⊔ fld 1 = compField := by
  rw [← IsGalois.fixedField_fixingSubgroup (fld 0 ⊔ fld 1),
    IntermediateField.fixingSubgroup_sup, IntermediateField.fixingSubgroup_fixedField,
    IntermediateField.fixingSubgroup_fixedField];
  apply congrArg IntermediateField.fixedField; ext g;
  change (lin 0 (π g) = 1 ∧ lin 1 (π g) = 1) ↔ π g = 1;
  exact (by decide +kernel : ∀ a : Q, (lin 0 a = 1 ∧ lin 1 a = 1) ↔ a = 1) _

private lemma lines_dist : Function.Injective fld := by
  intro i j e; have E := congrArg IntermediateField.fixingSubgroup e
  change
    (IntermediateField.fixedField _).fixingSubgroup =
      (IntermediateField.fixedField _).fixingSubgroup at E;
  rw [IntermediateField.fixingSubgroup_fixedField,
    IntermediateField.fixingSubgroup_fixedField] at E
  have W := congrArg (Subgroup.map π) E;
  change Subgroup.map π ((line i).ker.comap π) = Subgroup.map π ((line j).ker.comap π) at W;
  rw [Subgroup.map_comap_eq_self_of_surjective ontoπ,
    Subgroup.map_comap_eq_self_of_surjective ontoπ] at W
  apply
    (show ∀ i j : Fin 4, (∀ g : Q, (lin i g = 1 ↔ lin j g = 1)) → i = j by decide +kernel) i
      j;
  intro g; exact SetLike.ext_iff.mp W g

private lemma line_class (J : Subgroup Q) (idx : J.index = 3) :
    ∃ i : Fin 4, J = (line i).ker := by
  have hc := J.card_mul_index; rw [idx, cardQ] at hc; have h3 : Nat.card J = 3 := by omega
  have hj : J ≠ ⊥ := fun h ↦
    (by decide : (3 : ℕ) ≠ 1) (h3.symm.trans (Subgroup.card_eq_one.mpr h))
  obtain ⟨a, ha, ne⟩ :=
    not_forall.mp (mt (J.eq_bot_iff_forall.mpr) hj) |>.imp (fun a h ↦ not_imp.mp h)
  let s := Subgroup.zpowers a;
  have card : Nat.card (Subgroup.zpowers a) = 3 := by
    rw [Nat.card_zpowers];
    apply (orderOf_eq_iff (by decide)).mpr;
    exact
      (by decide +kernel :
            ∀ a : Q, a ≠ 1 → a ^ 3 = 1 ∧ ∀ n : Fin 3, (0 : ℕ) < n.val → a ^ n.val ≠ 1)
          a ne |>.imp_right
        (fun h n hn hp ↦ h ⟨n, hn⟩ hp)
  have eq : s = J :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr ha)
      (by change Nat.card J ≤ Nat.card (Subgroup.zpowers a); rw [card, h3]);
  obtain ⟨i, e⟩ := (by decide +kernel : ∀ a : Q, ∃ i : Fin 4, lin i a = 1) a; refine ⟨i, ?_⟩;
  rw [← eq]; apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr e);
  have V := (line i).ker.card_mul_index;
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (ontoLine i),
    Nat.card_congr Subgroup.topEquiv.toEquiv, cardC, cardQ] at V;
  omega

private lemma classify (M : IntermediateField ℚ L) :
    M ≤ compField ∧ Module.finrank ℚ M = 3 ↔ ∃ i, M = fld i := by
  constructor
  · rintro ⟨h, r⟩; let H := M.fixingSubgroup;
    have le : π.ker ≤ H := by
      have v := IntermediateField.fixingSubgroup_le h;
      simpa only [compField, IntermediateField.fixingSubgroup_fixedField] using v
    have idx : H.index = 3 := by rw [← idx_fixed, IsGalois.fixedField_fixingSubgroup]; exact r
    obtain ⟨i, e⟩ := line_class (H.map π) ((Subgroup.index_map_eq H ontoπ le).trans idx);
    refine ⟨i, ?_⟩; rw [← IsGalois.fixedField_fixingSubgroup M];
    apply congrArg IntermediateField.fixedField; change H = (line i).ker.comap π;
    rw [← e, Subgroup.comap_map_eq_self le]
  · rintro ⟨i, rfl⟩; refine ⟨IntermediateField.fixedField_le ?_, rk i⟩; intro g h;
    change line i (π g) = 1; rw [show π g = 1 from h, map_one]

private noncomputable abbrev T (i : Fin 4) : Subalgebra ℤ O :=
  ((fld i).toSubalgebra.restrictScalars ℤ).comap (algebraMap O L).toIntAlgHom

private lemma fixed (i : Fin 4) (x : O) : x ∈ T i ↔ ∀ t : U, χ i t = 1 → σ t x = x := by
  change (x : L) ∈ IntermediateField.fixedField _ ↔ _;
  rw [IntermediateField.mem_fixedField_iff]; constructor
  · intro h t ht; apply Subtype.ext; apply h (τ t); change line i (rho (α (α.symm t))) = 1;
    rw [MulEquiv.apply_symm_apply]; exact ht
  · intro h g hg; let t := α g; have eq := congrArg (fun a : O ↦ (a : L)) (h t hg);
    change (α.symm (α g)) (x : L) = (x : L) at eq;
    simpa only [MulEquiv.symm_apply_apply] using eq

private abbrev V :=
  C → ℤ

private noncomputable abbrev ev (i : Fin 4) (v : V) :=
  pack (v ∘ χ i)

private lemma surχ (i : Fin 4) : Function.Surjective (χ i) :=
  (ontoLine i).comp onto

private lemma ev_inj (i : Fin 4) : Function.Injective (ev i) := by
  intro a b H;
  have eq := basis.equivFun.symm.injective H; funext j; obtain ⟨u, rfl⟩ := surχ i j;
  exact congrFun eq u

private lemma memT (i : Fin 4) (x : O) : x ∈ T i ↔ ∃ v : V, ev i v = x := by
  rw [fixed]; obtain ⟨c, rfl⟩ := basis.equivFun.symm.surjective x; constructor
  · intro H; choose pick hp using surχ i; refine ⟨c ∘ pick, ?_⟩; apply congrArg pack;
    funext u; let w := pick (χ i u); let t := u * w⁻¹;
    have ht : χ i t = 1 := by
      rw [show χ i t = χ i u * (χ i w)⁻¹ from by simp [t], hp, mul_inv_cancel]
    have h := H t ht; rw [shift] at h; have v := congrFun (basis.equivFun.symm.injective h) u;
    simpa [t, w, Function.comp] using v
  · rintro ⟨a, H⟩ t h; have eq := basis.equivFun.symm.injective H; rw [← eq, shift];
    apply congrArg pack; funext u; dsimp only [Function.comp_apply];
    rw [map_mul, map_inv, h, inv_one, one_mul]

private noncomputable def iso (i : Fin 4) : V ≃ₗ[ℤ] (T i) :=
  let f : V →ₗ[ℤ] O :=
    { toFun := ev i, map_add' := fun a b ↦ basis.equivFun.symm.map_add (a ∘ χ i) (b ∘ χ i),
      map_smul' := fun n a ↦ basis.equivFun.symm.map_smul n (a ∘ χ i) }
  let g := LinearMap.codRestrict (T i).toSubmodule f (fun v ↦ (memT _ _).mpr ⟨v, rfl⟩)
  LinearEquiv.ofBijective g
    ⟨fun _ _ h ↦ ev_inj _ (congrArg Subtype.val h), fun x ↦ by
      obtain ⟨v, h⟩ := (memT _ _).mp x.property; exact ⟨v, Subtype.ext h⟩⟩

private noncomputable abbrev per (i : Fin 4) (j : C) : O :=
  ev i (Pi.single j 1)

private lemma per_mem (i : Fin 4) (j : C) : per i j ∈ T i :=
  (memT _ _).mpr ⟨_, rfl⟩

private lemma per_sum (i : Fin 4) (j : C) :
    per i j = ∑ u ∈ univ.filter (fun u : U ↦ χ i u = j), base u := by
  rw [per, ev, pack_sum, Finset.sum_filter]; apply Finset.sum_congr rfl; intro u _;
  by_cases H : χ i u = j <;> simp [Function.comp, Pi.single_apply, H]

private lemma per_inj (i : Fin 4) : Function.Injective (per i) := by
  intro a b eq;
  have H := congrFun (ev_inj i eq) a; by_contra ne;
  simp [ne] at H

private lemma per_shift (i : Fin 4) (t : U) (j : C) : σ t (per i j) = per i (χ i t * j) := by
  rw [per, ev, shift]; apply congrArg pack; funext u;
  change (Pi.single j 1 : V) (χ i (t⁻¹ * u)) = (Pi.single (χ i t * j) 1 : V) (χ i u);
  rw [map_mul, map_inv]; by_cases h : χ i u = χ i t * j
  · rw [h, inv_mul_cancel_left]; simp
  · have n : (χ i t)⁻¹ * χ i u ≠ j := fun e ↦ h (inv_mul_eq_iff_eq_mul.mp e);
    simp only [Pi.single_apply, ite_eq_right h, ite_eq_right n]

private lemma per_fix (i : Fin 4) (t : U) : σ t (per i 1) = per i 1 ↔ χ i t = 1 := by
  rw [per_shift, mul_one, (per_inj i).eq_iff]

private lemma generates (i : Fin 4) : ℚ⟮((per i 1) : L)⟯ = fld i := by
  rw [← IsGalois.fixedField_fixingSubgroup ℚ⟮((per i 1) : L)⟯];
  apply congrArg IntermediateField.fixedField; ext g
  have E : g ((per i 1) : L) = ((per i 1) : L) ↔ σ (α g) (per i 1) = per i 1 := by
    change _ ↔ RingOfIntegers.mapRingHom (α.symm (α g)).toRingHom _ = _;
    rw [MulEquiv.symm_apply_apply]; constructor
    · intro h; apply Subtype.ext; exact h
    · intro h; exact congrArg (fun v : O ↦ (v : L)) h
  rw [IntermediateField.mem_fixingSubgroup_iff];
  change (∀ x ∈ ℚ⟮((per i 1) : L)⟯, g x = x) ↔ χ i (α g) = 1; rw [← per_fix, ← E]; constructor
  · intro H; exact H _ (IntermediateField.mem_adjoin_simple_self ℚ _)
  · intro e x h;
    induction h using IntermediateField.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact e
    | algebraMap x => exact g.commutes x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]

private lemma per_degree (i : Fin 4) : (minpoly ℚ ((per i 1) : L)).natDegree = 3 := by
  rw [← IntermediateField.adjoin.finrank (per i 1).isIntegral_coe.tower_top, generates, rk]

private abbrev Co :=
  List ℤ

private noncomputable def E : Co → O
  | [] => 0
  | a :: v => (a : O) + z * E v

private def plus : Co → Co → Co
  | [], b => b
  | a, [] => a
  | a :: v, b :: w => (a + b) :: plus v w

private def neg (a : Co) : Co :=
  a.map (-·)

private def sub (a b : Co) : Co :=
  plus a (neg b)

private def sc (k : ℤ) (a : Co) : Co :=
  a.map (k * ·)

private def times : Co → Co → Co
  | [], _ => []
  | a :: v, w => plus (sc a w) (0 :: times v w)

private def mono : ℕ → Co
  | 0 => [1]
  | n + 1 => 0 :: mono n

private def pol (xs : List ℕ) : Co :=
  xs.foldr (fun n a ↦ plus (mono n) a) []

private lemma plusE (a b : Co) : E (plus a b) = E a + E b := by
  induction a generalizing b with
  | nil => simp [plus, E]
  | cons x v ih =>
    cases b with
    | nil => simp [plus, E]
    | cons y w => simp [plus, E, ih]; ring

private lemma negE (a : Co) : E (neg a) = -E a := by
  induction a with
  | nil => simp [neg, E]
  | cons x v ih => change _ + z * E (neg v) = -(_ + z * E v); rw [ih]; push_cast; ring

private lemma subE (a b : Co) : E (sub a b) = E a - E b := by
  rw [sub, plusE, negE, sub_eq_add_neg]

private lemma scE (k : ℤ) (a : Co) : E (sc k a) = (k : O) * E a := by
  induction a with
  | nil => simp [sc, E]
  | cons x v ih =>
    change ((k * x : ℤ) : O) + z * E (sc k v) = _ * (_ + z * E v)
    rw [ih, Int.cast_mul]; ring

private lemma timesE (a b : Co) : E (times a b) = E a * E b := by
  induction a with
  | nil => simp [times, E]
  | cons x v ih =>
    rw [times, plusE, scE]
    change _ + (((0 : ℤ) : O) + z * E (times v b)) = (_ + z * E v) * E b;
    rw [ih, Int.cast_zero]; ring

private lemma monoE (k : ℕ) : E (mono k) = z ^ k := by
  induction k with
  | zero => simp [mono, E]
  | succ k ih => simp [mono, E, ih, pow_succ']

private lemma polE (v : List ℕ) : E (pol v) = (v.map (z ^ ·)).sum := by
  induction v with
  | nil => rfl
  | cons x v ih => change E (plus (mono x) (pol v)) = _; rw [plusE, monoE, ih]; rfl

private lemma zeroE (a : Co) (h : a.all (· == 0) = true) : E a = 0 := by
  induction a with
  | nil => rfl
  | cons x v ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [E, h.1, ih h.2]; simp

private abbrev phi : Co :=
  [1, -1, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 1, 0, 0,
    -1, 0, 0, 0, 1, 0, 0, -1, 0, 0, 1, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0,
    -1, 0, 1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, -1, 1]

private lemma phiE : E phi = 0 := by
  let f (k : ℕ) := sub (mono k) [1];
  have H : E (times (times (f 7) (f 13)) phi) = E (times (f 91) (f 1)) := by
    apply sub_eq_zero.mp; rw [← subE]; exact zeroE _ (by decide +kernel)
  simp only [timesE, f, subE, monoE, show E [1] = 1 by simp [E], Z.pow_eq_one, sub_self,
    zero_mul] at H
  exact
    (mul_eq_zero.mp H).resolve_left
      (mul_ne_zero (sub_ne_zero.mpr (fun h ↦ (by decide : ¬91 ∣ 7) (Z.dvd_of_pow_eq_one _ h)))
        (sub_ne_zero.mpr (fun h ↦ (by decide : ¬91 ∣ 13) (Z.dvd_of_pow_eq_one _ h))))

private lemma cert (a b q : Co) (H : (sub (sub a b) (times q phi)).all (· == 0) = true) :
    E a = E b := by
  have h := zeroE _ H;
  simpa only [subE, timesE, phiE, mul_zero, sub_zero, sub_eq_zero] using h

private abbrev ix (b : Bool) : Fin 4 :=
  if b then 2 else 3

private abbrev c (j : Fin 3) : C :=
  Multiplicative.ofAdd (j.val : ZMod 3)

private abbrev ex (b : Bool) (j : Fin 3) : List ℕ :=
  (if b then
      ![[1, 2, 4, 8, 16, 17, 23, 27, 32, 34, 37, 45, 46, 54, 57, 59, 64, 68, 74, 75, 83, 87,
          89, 90],
        [9, 15, 18, 19, 25, 29, 30, 31, 33, 36, 38, 41, 50, 53, 55, 58, 60, 61, 62, 66, 72,
          73, 76, 82],
        [3, 5, 6, 10, 11, 12, 20, 22, 24, 40, 43, 44, 47, 48, 51, 67, 69, 71, 79, 80, 81, 85,
          86, 88]]
    else
      ![[1, 3, 8, 9, 10, 11, 19, 24, 27, 30, 33, 34, 57, 58, 61, 64, 67, 72, 80, 81, 82, 83,
          88, 90],
        [2, 6, 16, 18, 20, 22, 23, 25, 31, 37, 38, 43, 48, 53, 54, 60, 66, 68, 69, 71, 73, 75,
          85, 89],
        [4, 5, 12, 15, 17, 29, 32, 36, 40, 41, 44, 45, 46, 47, 50, 51, 55, 59, 62, 74, 76, 79,
          86, 87]])
    j

private lemma explicitE (b : Bool) (j : Fin 3) : per (ix b) (c j) = E (pol (ex b j)) := by
  rw [per_sum, polE, ←
    List.sum_toFinset (fun n : ℕ ↦ z ^ n) ((by decide +kernel : ∀ b j, (ex b j).Nodup) b j)]
  have H :
    (univ.filter (fun u : U ↦ χ (ix b) u = c j)).image (fun u : U ↦ u.val.val) =
      (ex b j).toFinset :=
    (by decide +kernel :
        ∀ b j,
          (univ.filter (fun u : U ↦ χ (ix b) u = c j)).image (fun u : U ↦ u.val.val) =
            (ex b j).toFinset)
      b j
  rw [← H, Finset.sum_image (fun _ _ _ _ e ↦ Units.ext ((ZMod.val_injective _) e))]

private noncomputable abbrev e (b : Bool) (j : Fin 3) : O :=
  per (ix b) (c j)

private abbrev constants (b : Bool) : Fin 3 → Fin 3 → Fin 3 → ℤ :=
  if b then
    ![![![19, 22, 20], ![-8, -10, -12], ![-10, -12, -8]],
      ![![-8, -10, -12], ![20, 19, 22], ![-12, -8, -10]],
      ![![-10, -12, -8], ![-12, -8, -10], ![22, 20, 19]]]
  else
    ![![![22, 21, 18], ![-9, -12, -9], ![-12, -9, -9]],
      ![![-9, -12, -9], ![18, 22, 21], ![-9, -9, -12]],
      ![![-12, -9, -9], ![-9, -9, -12], ![21, 18, 22]]]

private lemma addition (b : Bool) : e b 0 + e b 1 + e b 2 = 1 := by
  simp only [e, explicitE, ← plusE]; rw [← show E [1] = 1 by simp [E]]; cases b
  · apply cert _ _ [-1, 0, 1, 2, 3, 4, 5, 6, 6, 6, 6, 6, 6, 6, 5, 4, 3, 2, 1]; decide +kernel
  · apply cert _ _ [-1, 0, 1, 2, 3, 4, 5, 6, 6, 6, 6, 6, 6, 6, 5, 4, 3, 2, 1]; decide +kernel

private lemma products (b : Bool) (j : Fin 2) :
    e b 0 * e b j.castSucc =
      (constants b 0 j.castSucc 0 : O) * e b 0 + (constants b 0 j.castSucc 1 : O) * e b 1 +
        (constants b 0 j.castSucc 2 : O) * e b 2 := by
  simp only [e, explicitE, ← scE, ← plusE, ← timesE]; cases b <;> fin_cases j
  · apply
      cert _ _
        [0, -22, -42, -64, -80, -98, -118, -118, -118, -118, -116, -118, -114, -92, -68, -44,
          -22, -2, 16, 32, 14, 14, 14, 11, 7, 2, -2, -6, -8, -6, -7, -4, 3, 3, 3, 5, 8, 15,
          19, 19, 23, 25, 21, 17, 17, 14, 14, 12, 4, 0, -4, -9, -9, -14, -18, -14, -15, -18,
          -20, -20, -15, -9, -5, 0, 2, 6, 9, 11, 13, 14, 16, 17, 13, 9, 7, 4, 5, 5, 4, 4, 1,
          -3, -3, -5, -2, 3, 8, 12, 15, 13, 13, 10, 11, 12, 14, 15, 16, 14, 13, 9, 7, 5, 4, 4,
          4, 3, 3, 1, 1];
    decide +kernel
  · apply
      cert _ _
        [0, 9, 21, 31, 40, 50, 62, 63, 63, 61, 61, 62, 62, 51, 42, 31, 24, 16, 8, -3, 7, 9,
          13, 14, 13, 16, 21, 20, 19, 16, 13, 15, 12, 9, 8, 6, 5, 6, 1, -2, -1, -1, -1, 2, -3,
          -3, -1, -2, 1, 3, 2, 4, 6, 7, 9, 7, 6, 7, 9, 7, 5, 0, -2, -2, -1, -3, -3, -4, -1, 2,
          2, 4, 7, 12, 14, 15, 14, 15, 15, 15, 13, 13, 10, 11, 9, 7, 4, 5, 4, 6, 4, 6, 5, 7,
          6, 7, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2, 1, 1];
    decide +kernel
  · apply
      cert _ _
        [0, -19, -37, -55, -73, -91, -109, -109, -108, -110, -110, -112, -112, -94, -75, -61,
          -41, -22, -2, 14, -4, -3, 1, 0, 3, 3, 5, 6, 10, 8, 4, 0, 2, 2, 1, 1, 4, 6, 6, 8, 9,
          5, 3, 6, 9, 10, 8, 7, 9, 9, 8, 8, 3, -1, 5, 5, 3, 1, 0, 5, 5, 1, 1, 1, 2, 7, 6, 4,
          6, 10, 11, 11, 6, 6, 8, 5, 3, 4, 2, 5, 9, 9, 6, 5, 5, 5, 5, 2, 3, 4, 3, 1, 3, 1, 2,
          5, 7, 7, 9, 9, 10, 10, 9, 8, 8, 6, 4, 3, 1];
    decide +kernel
  · apply
      cert _ _
        [0, 8, 16, 28, 36, 48, 60, 60, 60, 62, 63, 68, 68, 57, 49, 43, 30, 19, 4, -8, 5, 6, 7,
          7, 4, 5, 7, 3, 0, -1, 3, 7, 8, 5, 5, 6, 6, 4, 3, 2, 7, 11, 14, 15, 16, 13, 14, 14,
          10, 7, 5, 6, 11, 10, 5, 4, 3, 2, 3, -2, -3, -1, 2, 8, 8, 5, 8, 13, 12, 11, 9, 10,
          13, 14, 10, 10, 7, 7, 8, 7, 3, 5, 6, 7, 7, 7, 6, 9, 9, 8, 7, 6, 4, 5, 4, 3, 3, 3, 2,
          2, 1];
    decide +kernel

private noncomputable abbrev ep (b : Bool) (j : Fin 3) : fld (ix b) :=
  ⟨(e b j : L), per_mem _ _⟩

private noncomputable abbrev et (b : Bool) (j : Fin 3) : T (ix b) :=
  ⟨e b j, per_mem _ _⟩

private lemma c_add (i j : Fin 3) : c (i + j) = c i * c j :=
  (by decide +kernel : ∀ i j : Fin 3, c (i + j) = c i * c j) i j

private lemma translate (b : Bool) (k : Fin 3) :
    ∃ t : U, ∀ j : Fin 3, σ t (e b j) = e b (k + j) := by
  obtain ⟨t, H⟩ := surχ (ix b) (c k);
  refine ⟨t, fun j ↦ ?_⟩; change σ t (per _ _) = _; rw [per_shift, H, ← c_add]

private lemma square0 (b : Bool) :
    e b 0 ^ 2 =
      (constants b 0 0 0 : O) * e b 0 + (constants b 0 0 1 : O) * e b 1 +
        (constants b 0 0 2 : O) * e b 2 :=
  by rw [pow_two]; exact products b 0

private noncomputable abbrev cubic {R : Type*} [CommRing R] (b : Bool) : R[X] :=
  if b then X ^ 3 - X ^ 2 - 30 * X + 64 else X ^ 3 - X ^ 2 - 30 * X - 27

private lemma cubic_zero (b : Bool) : (cubic b).eval (e b 0) = 0 := by
  have A := addition b; have B := square0 b; have H := products b 1
  cases b
  · rw [show (1 : Fin 2).castSucc = (1 : Fin 3) by decide] at H
    rw [show constants false 0 1 0 = (-9 : ℤ) by decide +kernel,
      show constants false 0 1 1 = (-12 : ℤ) by decide +kernel,
      show constants false 0 1 2 = (-9 : ℤ) by decide +kernel] at H
    rw [show constants false 0 0 0 = (22 : ℤ) by decide +kernel,
      show constants false 0 0 1 = (21 : ℤ) by decide +kernel,
      show constants false 0 0 2 = (18 : ℤ) by decide +kernel] at B
    simp only [Int.cast_neg, Int.cast_ofNat] at H B
    have V : e false 2 = 1 - e false 0 - e false 1 := by linear_combination A
    rw [V] at H B
    change Polynomial.eval (e false 0) (X ^ 3 - X ^ 2 - 30 * X - 27) = 0
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
    linear_combination (e false 0 + (3 : O)) * B + 3 * H
  · rw [show (1 : Fin 2).castSucc = (1 : Fin 3) by decide] at H
    rw [show constants true 0 1 0 = (-8 : ℤ) by decide +kernel,
      show constants true 0 1 1 = (-10 : ℤ) by decide +kernel,
      show constants true 0 1 2 = (-12 : ℤ) by decide +kernel] at H
    rw [show constants true 0 0 0 = (19 : ℤ) by decide +kernel,
      show constants true 0 0 1 = (22 : ℤ) by decide +kernel,
      show constants true 0 0 2 = (20 : ℤ) by decide +kernel] at B
    simp only [Int.cast_neg, Int.cast_ofNat] at H B
    have V : e true 2 = 1 - e true 0 - e true 1 := by linear_combination A
    rw [V] at H B
    change Polynomial.eval (e true 0) (X ^ 3 - X ^ 2 - 30 * X + 64) = 0
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
    linear_combination (e true 0 + (-2 : O)) * B + 2 * H

private lemma minp (b : Bool) : minpoly ℚ ((e b 0) : L) = cubic b := by
  have I : IsIntegral ℚ ((e b 0) : L) := (e b 0).isIntegral_coe.tower_top
  have Z := congrArg (algebraMap O L) (cubic_zero b);
  have R : aeval ((e b 0) : L) (cubic b : ℚ[X]) = 0 := by
    cases b <;> simpa [cubic, map_ofNat] using Z
  have D : (minpoly ℚ ((e b 0) : L)).natDegree = 3 := per_degree _
  symm; apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic I) _ (minpoly.dvd _ _ R)
  · rw [D]; cases b <;> dsimp [cubic] <;> compute_degree!
  · cases b <;> dsimp [cubic] <;> monicity!

private lemma tr_tower (b : Bool) (x : fld (ix b)) :
    Algebra.trace ℚ L (x : L) = (24 : ℚ) * Algebra.trace ℚ (fld (ix b)) x := by
  have W := Module.finrank_mul_finrank ℚ (↥(fld (ix b))) L;
  rw [rk, IsCyclotomicExtension.finrank L (cyclotomic.irreducible_rat (by decide : 0 < 91)),
    show Nat.totient 91 = 72 by decide +kernel] at W
  have F : Module.finrank (↥(fld (ix b))) L = 24 := by omega
  rw [← Algebra.trace_trace (R := ℚ) (S := ↥(fld (ix b))) (T := L) (x : L)];
  change
    Algebra.trace ℚ _ (Algebra.trace (↥(fld (ix b))) L (algebraMap (↥(fld (ix b))) L x)) = _;
  rw [Algebra.trace_algebraMap, F, map_nsmul]; simp [nsmul_eq_mul]

private lemma tr_same (b : Bool) {x y : fld (ix b)} (t : U) (H : τ t (x : L) = (y : L)) :
    Algebra.trace ℚ (fld (ix b)) x = Algebra.trace ℚ (fld (ix b)) y := by
  have a := Algebra.trace_eq_of_algEquiv (τ t) (x : L); rw [H, tr_tower, tr_tower] at a;
  linarith

private lemma ep_val (b : Bool) (j : Fin 3) :
    (fld (ix b)).val.toRingHom (ep b j) = algebraMap O L (e b j) :=
  rfl

private lemma tr_each (b : Bool) (j : Fin 3) : Algebra.trace ℚ (fld (ix b)) (ep b j) = 1 := by
  have tr (j : Fin 3) :
    Algebra.trace ℚ (fld (ix b)) (ep b 0) = Algebra.trace ℚ (fld (ix b)) (ep b j) := by
    obtain ⟨t, h⟩ := translate b j; apply tr_same b t;
    exact congrArg (fun x : O ↦ (x : L)) (by simpa only [add_zero] using h 0)
  have add : ep b 0 + ep b 1 + ep b 2 = 1 := by
    apply (fld (ix b)).val.injective;
    simp only [map_add, map_one, ep_val];
    simpa only [map_add, map_one] using congrArg (algebraMap O L) (addition b)
  have one : Algebra.trace ℚ (fld (ix b)) 1 = 3 := by
    simpa only [map_one, rk, nsmul_eq_mul, mul_one, Nat.cast_ofNat] using
      Algebra.trace_algebraMap (R := ℚ) (S := ↥(fld (ix b))) 1
  have A := congrArg (Algebra.trace ℚ (↥(fld (ix b)))) add;
  rw [map_add, map_add, one, ← tr 1, ← tr 2] at A; rw [← tr j]; linarith

private lemma tr_base (b : Bool) (k : Fin 2) :
    Algebra.trace ℚ (fld (ix b)) (ep b 0 * ep b k.castSucc) = (if k = 0 then 61 else -30) := by
  have h := products b k;
  have eq :
    ep b 0 * ep b k.castSucc =
      (constants b 0 k.castSucc 0 : ℤ) • ep b 0 + (constants b 0 k.castSucc 1 : ℤ) • ep b 1 +
        (constants b 0 k.castSucc 2 : ℤ) • ep b 2 :=
    by
    apply (fld (ix b)).val.injective;
    simp only [zsmul_eq_mul, map_mul, map_add, map_intCast, ep_val];
    simpa only [map_mul, map_add, map_intCast] using congrArg (algebraMap O L) h
  rw [eq, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, tr_each, tr_each, tr_each];
  cases b <;> fin_cases k <;> norm_num [constants]

private lemma gram (b : Bool) (i j : Fin 3) :
    Algebra.trace ℚ (fld (ix b)) (ep b i * ep b j) = (if i = j then 61 else -30) := by
  have rotate (s : Fin 3) (k : Fin 2) :
    Algebra.trace ℚ (fld (ix b)) (ep b s * ep b (s + k.castSucc)) =
      (if k = 0 then 61 else -30) :=
    by
    obtain ⟨t, h⟩ := translate b s; rw [← tr_base b k]; symm; apply tr_same b t;
    change τ t (((e b 0) : L) * ((e b k.castSucc) : L)) = _; rw [map_mul];
    have h0 := congrArg (fun x : O ↦ (x : L)) (h 0);
    have h1 := congrArg (fun x : O ↦ (x : L)) (h k.castSucc); rw [add_zero] at h0;
    exact congrArg₂ (· * ·) h0 h1
  fin_cases i <;> fin_cases j <;>
    first
    | exact rotate 0 0
    | exact rotate 1 0
    | exact rotate 2 0
    | exact rotate 0 1
    | exact rotate 1 1
    | exact rotate 2 1
    | rw [mul_comm];
      first
      | exact rotate 0 1
      | exact rotate 1 1
      | exact rotate 2 1

private noncomputable abbrev iso3 (b : Bool) : (Fin 3 → ℤ) ≃ₗ[ℤ] T (ix b) :=
  iso (ix b)

private lemma iso_e (b : Bool) (k : Fin 3) : iso3 b (Pi.single k 1) = et b k := by
  apply Subtype.ext; change ev (ix b) _ = ev (ix b) _; apply congrArg (ev _);
  change (Pi.single k 1 : Fin 3 → ℤ) = Pi.single (c k) 1; funext j;
  fin_cases k <;> fin_cases j <;> rfl

private lemma iso_sum (b : Bool) (v : Fin 3 → ℤ) :
    iso3 b v = v 0 • et b 0 + v 1 • et b 1 + v 2 • et b 2 := by
  have V :
    v = v 0 • (Pi.single 0 1 : Fin 3 → ℤ) + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
    funext j; fin_cases j <;> simp
  conv_lhs => rw [V]; rw [map_add, map_add, map_smul, map_smul, map_smul, iso_e, iso_e, iso_e]

private lemma idx (b : Bool) :
    (Algebra.adjoin ℤ ({et b 0} : Set (T (ix b)))).toSubmodule.toAddSubgroup.index =
      (if b then 2 else 3) := by
  let T' := T (ix b); let x : T' := et b 0; let A := Algebra.adjoin ℤ ({ x } : Set T');
  let F : T' →ₐ[ℤ] L := ((algebraMap O L).toIntAlgHom).comp T'.val
  have inj : Function.Injective F := fun _ _ h ↦ Subtype.ext (Subtype.ext h);
  have I : IsIntegral ℤ x := (isIntegral_algHom_iff F inj).mp (x : O).isIntegral_coe
  have im : IsIntegral ℤ ((x : O) : L) := (x : O).isIntegral_coe;
  have D : (minpoly ℚ ((x : O) : L)).natDegree = 3 := per_degree _
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ im,
    (minpoly.monic im).natDegree_map] at D;
  have Z' : (minpoly ℤ x).natDegree = 3 := by rw [← minpoly.algHom_eq F inj]; exact D
  let pb := Algebra.adjoin.powerBasis' I;
  let BB := pb.basis.reindex (finCongr ((Algebra.adjoin.powerBasis'_dim I).trans Z'));
  let B := Module.Basis.ofEquivFun (iso3 b).symm
  have P (j : Fin 3) : ((BB j) : T') = x ^ j.val := by
    dsimp only [BB, pb];
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, Algebra.adjoin.powerBasis'_gen];
    rfl
  let M : Matrix (Fin 3) (Fin 3) ℤ :=
    ![![1, 1, constants b 0 0 0], ![1, 0, constants b 0 0 1], ![1, 0, constants b 0 0 2]]
  have V (j : Fin 3) : iso3 b (fun i ↦ M i j) = x ^ j.val := by
    fin_cases j
    · rw [iso_sum]; apply Subtype.ext;
      change (1 : ℤ) • e b 0 + 1 • e b 1 + 1 • e b 2 = (e b 0) ^ 0;
      simp only [one_smul, pow_zero]; exact addition b
    · rw [iso_sum]; change (1 : ℤ) • et b 0 + (0 : ℤ) • et b 1 + (0 : ℤ) • et b 2 = x ^ 1;
      simp [x]
    · rw [iso_sum]; apply Subtype.ext;
      change
        (constants b 0 0 0 : ℤ) • e b 0 + (constants b 0 0 1 : ℤ) • e b 1 +
            (constants b 0 0 2 : ℤ) • e b 2 =
          (e b 0) ^ 2;
      simpa only [zsmul_eq_mul] using (square0 b).symm
  rw [AddSubgroup.index_eq_natAbs_det B _ BB, Module.Basis.det_apply];
  have h : B.toMatrix (fun j ↦ ((BB j) : T')) = M := by
    ext i j;
    rw [Module.Basis.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply, P, ← V j,
      LinearEquiv.symm_apply_apply]
  rw [h, Matrix.det_fin_three]; cases b <;> decide +kernel

private abbrev Ip (A : Type*) [CommRing A] (p : ℕ) : Ideal A :=
  Ideal.span {(p : A)}

private abbrev Rmod (A : Type*) [CommRing A] (p : ℕ) :=
  A ⧸ Ip A p

private noncomputable abbrev red (A : Type*) [CommRing A] (p : ℕ) : A →+* Rmod A p :=
  Ideal.Quotient.mk _

private lemma red_eq {A ι : Type*} [CommRing A] (f : (ι → ℤ) ≃ₗ[ℤ] A) (p : ℕ) (x y : ι → ℤ) :
    red A p (f x) = red A p (f y) ↔ ∀ j, (x j : ZMod p) = (y j : ZMod p) := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]; constructor
  · rintro ⟨v, h⟩ j; obtain ⟨v, rfl⟩ := f.surjective v
    have e : x - y = (p : ℤ) • v :=
      f.injective (by rw [map_sub, map_smul, zsmul_eq_mul, Int.cast_natCast]; exact h)
    apply sub_eq_zero.mp; rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd];
    exact ⟨v j, congrFun e j⟩
  · intro h; let v : ι → ℤ := fun j ↦ (x j - y j) / p; refine ⟨f v, ?_⟩
    have e : x - y = (p : ℤ) • v := by
      funext j;
      change x j - y j = (p : ℤ) * ((x j - y j) / p); symm; apply Int.mul_ediv_cancel';
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp; rw [Int.cast_sub, h, sub_self]
    rw [← map_sub, e, map_smul, zsmul_eq_mul, Int.cast_natCast]

private noncomputable def modEquiv {A ι : Type*} [CommRing A] (f : (ι → ℤ) ≃ₗ[ℤ] A) (p : ℕ)
    [NeZero p] : (ι → ZMod p) ≃ Rmod A p :=
  Equiv.ofBijective (fun v ↦ red A p (f (fun j ↦ (v j).val)))
    ⟨fun a b h ↦ by
      funext j;
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using (red_eq f p _ _).mp h j,
      fun r ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r;
      obtain ⟨a, rfl⟩ := f.surjective x; refine ⟨fun j ↦ (a j : ZMod p), ?_⟩;
      apply (red_eq f p _ _).mpr; intro j;
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]⟩

private lemma mod_char {A ι : Type*} [CommRing A] [Nonempty ι] (f : (ι → ℤ) ≃ₗ[ℤ] A) (p : ℕ)
    [P : Fact p.Prime] : CharP (Rmod A p) p := by
  let _ : Nontrivial (Rmod A p) := Equiv.nontrivial (modEquiv f p).symm;
  apply (CharP.charP_iff_prime_eq_zero P.out).mpr; change (p : Rmod A p) = 0;
  rw [← map_natCast (red A p) p, Ideal.Quotient.eq_zero_iff_mem];
  exact Ideal.subset_span (by simp)

private lemma desc (b : Bool) (p : ℕ) (x y : T (ix b))
    (h : red O p (x : O) = red O p (y : O)) : red (T (ix b)) p x = red (T (ix b)) p y := by
  obtain ⟨a, rfl⟩ := (iso (ix b)).surjective x; obtain ⟨d, rfl⟩ := (iso (ix b)).surjective y;
  apply (red_eq (iso (ix b)) p _ _).mpr; intro j; obtain ⟨u, rfl⟩ := surχ (ix b) j;
  exact (red_eq basis.equivFun.symm p _ _).mp h u

private lemma arith_frob (p : ℕ) [P : Fact p.Prime] (D : p.Coprime 91) (x : O) :
    red O p (σ (ZMod.unitOfCoprime p D) x) = (red O p x) ^ p := by
  let _ : CharP (Rmod O p) p := mod_char basis.equivFun.symm p
  let t := ZMod.unitOfCoprime p D
  let l : O →+* Rmod O p := (red O p).comp (σ t)
  let r : O →+* Rmod O p := (frobenius (Rmod O p) p).comp (red O p)
  have root : l z = r z := by
    change red O p (σ t z) = (red O p z) ^ p; rw [sz, ← map_pow];
    apply congrArg (red O p); exact (pow_eq_pow_mod p Z.pow_eq_one).symm
  obtain ⟨v, rfl⟩ := basis.equivFun.symm.surjective x; change l (pack v) = r (pack v);
  rw [pack_sum, map_sum l, map_sum r]; apply Finset.sum_congr rfl; intro u _;
  change l ((v u : O) * z ^ u.val.val) = r ((v u : O) * z ^ u.val.val);
  rw [l.map_mul, r.map_mul, l.map_pow, r.map_pow, root, map_intCast, map_intCast]

private lemma mod_shift (b : Bool) (p : ℕ) [P : Fact p.Prime] (D : p.Coprime 91)
    (v : C → ZMod p) :
    (modEquiv (iso (ix b)) p v) ^ p =
      modEquiv (iso (ix b)) p (fun j ↦ v ((χ (ix b) (ZMod.unitOfCoprime p D))⁻¹ * j)) := by
  let i := ix b; let t := ZMod.unitOfCoprime p D; let a : C → ℤ := fun j ↦ (v j).val
  change red (T i) p (iso i a) ^ p = red _ p (iso i _); rw [← map_pow]; apply desc b;
  change red O p ((ev i a) ^ p) = red O p (ev i (fun j ↦ a ((χ i t)⁻¹ * j)));
  rw [map_pow, ← arith_frob p D]; apply congrArg (red O p);
  change σ t (pack (a ∘ χ i)) = pack _; rw [shift]; apply congrArg pack; funext j;
  dsimp only [Function.comp_apply]; rw [map_mul, map_inv]

private lemma field_fixed_card (F : Type*) [Field F] (p : ℕ) [P : Fact p.Prime] [CharP F p] :
    Nat.card { x : F // x ^ p = x } = p := by
  classical
  let S := Polynomial.primeSubfieldFinset F p;
  have e (x : F) : x ^ p = x ↔ x ∈ S := by
    have ne : (X ^ p - X : F[X]) ≠ 0 :=
      ne_zero_of_natDegree_gt (by rw [natDegree_X_pow_sub_X P.out.one_lt]; exact P.out.pos)
    change _ ↔ x ∈ (Polynomial.primeSubfieldFinset F p).val;
    rw [← Polynomial.roots_X_pow_char_sub_X F p, mem_roots ne, IsRoot.def]; simp [sub_eq_zero]
  rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card, Fintype.card_coe,
    Polynomial.card_primeSubfieldFinset]

private lemma count_max (A : Type*) [CommRing A] [Finite A] [Nontrivial A] [IsReduced A]
    (p : ℕ) [P : Fact p.Prime] [CharP A p] :
    Nat.card { x : A // x ^ p = x } = p ^ (Nat.card (MaximalSpectrum A)) := by
  classical
  let _ : IsArtinianRing A := isArtinian_of_finite (R := A) (M := A);
  let _ : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  let K (m : MaximalSpectrum A) := A ⧸ m.asIdeal;
  let _ (m : MaximalSpectrum A) : Field (K m) := Ideal.Quotient.field _
  let _ (m : MaximalSpectrum A) : CharP (K m) p :=
    (CharP.charP_iff_prime_eq_zero P.out).mpr
      (by rw [← map_natCast (Ideal.Quotient.mk m.asIdeal) p, CharP.cast_eq_zero, map_zero])
  let g := IsArtinianRing.equivPi A
  have eq (x : A) : x ^ p = x ↔ ∀ m, (g x m) ^ p = g x m := by
    rw [← g.injective.eq_iff (a := x ^ p) (b := x), map_pow]; exact funext_iff
  rw [Nat.card_congr
      ((g.toEquiv.subtypeEquiv (q := fun w ↦ ∀ m, (w m) ^ p = w m) eq).trans
        (Equiv.subtypePiEquivPi (p := fun m (x : K m) ↦ x ^ p = x))),
    Nat.card_pi];
  simp only [field_fixed_card _ p, Finset.prod_const, Finset.card_univ,
    Nat.card_eq_fintype_card]

private lemma group_fixed_card (p : ℕ) (a : C) :
    Nat.card { v : C → ZMod p // (fun j ↦ v (a⁻¹ * j)) = v } = p ^ (if a = 1 then 3 else 1) := by
  classical
  by_cases A : a = 1
  · subst a;
    let G : { v : C → ZMod p // (fun j ↦ v ((1 : C)⁻¹ * j)) = v } ≃ (C → ZMod p) :=
      { toFun := Subtype.val, invFun := fun v ↦ ⟨v, by simp⟩, left_inv := fun _ ↦ rfl,
        right_inv := fun _ ↦ rfl };
    rw [Nat.card_congr G, Nat.card_fun, Nat.card_zmod, cardC, ite_eq_left rfl]
  · have gen : ∀ j : C, j = 1 ∨ j = a⁻¹ ∨ j = a⁻¹ * a⁻¹ :=
      (by decide +kernel : ∀ a : C, a ≠ 1 → ∀ j : C, j = 1 ∨ j = a⁻¹ ∨ j = a⁻¹ * a⁻¹) a A
    let G : { v : C → ZMod p // (fun j ↦ v (a⁻¹ * j)) = v } ≃ ZMod p :=
      { toFun := fun v ↦ v.val 1
        invFun := fun x ↦ ⟨fun _ ↦ x, rfl⟩
        right_inv := fun _ ↦ rfl
        left_inv := by
          intro v; apply Subtype.ext; funext j; have h := congrFun v.property 1;
          have k := congrFun v.property a⁻¹; simp only [mul_one] at h;
          rcases gen j with rfl | rfl | rfl
          · rfl
          · exact h.symm
          · exact (k.trans h).symm }
    rw [Nat.card_congr G, Nat.card_zmod, ite_eq_right A, pow_one]

private lemma splitting (b : Bool) (p : ℕ) [P : Fact p.Prime] (D : p.Coprime 91) :
    let A := Rmod (T (ix b)) p;
    let a := χ (ix b) (ZMod.unitOfCoprime p D)
    IsReduced A ∧
      Nat.card A = p ^ 3 ∧ Nat.card (MaximalSpectrum A) = (if a = 1 then 3 else 1) := by
  intro A a; let g := modEquiv (iso (ix b)) p; let _ : Finite A := Finite.of_equiv _ g;
  let _ : Nontrivial A := Equiv.nontrivial g.symm;
  let _ : CharP A p := mod_char (iso (ix b)) p
  have shift (v : C → ZMod p) : (g v) ^ p = g (fun j ↦ v (a⁻¹ * j)) := mod_shift b p D v
  have inj : Function.Injective (fun x : A ↦ x ^ p) := by
    rintro x y h;
    obtain ⟨v, rfl⟩ := g.surjective x; obtain ⟨w, rfl⟩ := g.surjective y;
    change (g v) ^ p = (g w) ^ p at h; rw [shift, shift] at h; apply congrArg g; funext j;
    simpa only [inv_mul_cancel_left] using congrFun (g.injective h) (a * j)
  let _ : IsReduced A :=
    (isReduced_iff_pow_one_lt p P.out.one_lt).mpr
      (fun x h ↦ inj (h.trans (zero_pow P.out.ne_zero).symm))
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [← Nat.card_congr g, Nat.card_fun, Nat.card_zmod, cardC]
  · apply (Nat.pow_right_inj P.out.one_lt).mp; rw [← count_max A p, ← group_fixed_card p a];
    exact (Nat.card_congr (g.subtypeEquiv (fun v ↦ by rw [shift, g.injective.eq_iff]))).symm

private lemma fixes_gen (x : L) (g : L ≃ₐ[ℚ] L) : g ∈ (ℚ⟮x⟯).fixingSubgroup ↔ g x = x := by
  rw [IntermediateField.mem_fixingSubgroup_iff]; constructor
  · intro h; exact h _ (IntermediateField.mem_adjoin_simple_self ℚ x)
  · intro h y hy;
    induction hy using IntermediateField.adjoin_induction with
    | mem y h' => rw [Set.mem_singleton_iff.mp h']; exact h
    | algebraMap a => exact g.commutes a
    | add a b _ _ ha hb => rw [map_add, ha, hb]
    | inv a _ ha => rw [map_inv₀, ha]
    | mul a b _ _ ha hb => rw [map_mul, ha, hb]

private lemma axial (x : O) (n k : ℕ) (xv : x = z ^ k) (X : IsPrimitiveRoot x n) (N : 1 < n)
    (i : Fin 4) : fld i ≤ ℚ⟮(x : L)⟯ ↔ ∀ t : U, t.val.val % n = 1 → χ i t = 1 := by
  have mp (t : U) : σ t x = x ^ t.val.val := by rw [xv, map_pow, sz, pow_right_comm]
  have fix (t : U) : τ t ∈ (ℚ⟮(x : L)⟯).fixingSubgroup ↔ t.val.val % n = 1 := by
    rw [fixes_gen];
    have h : τ t (x : L) = (x : L) ↔ σ t x = x :=
      ⟨fun e ↦ Subtype.ext e, congrArg (fun a : O ↦ (a : L))⟩
    rw [h, mp, pow_eq_pow_mod _ X.pow_eq_one]; constructor
    · intro h; apply X.pow_inj (Nat.mod_lt _ (by omega)) N; simpa using h
    · intro h; rw [h, pow_one]
  have mem (t : U) : τ t ∈ ker i ↔ χ i t = 1 := by
    change line i (rho (α (α.symm t))) = 1 ↔ _;
    rw [MulEquiv.apply_symm_apply]; rfl
  constructor
  · intro H t ht; have le := IntermediateField.fixingSubgroup_le H;
    rw [fld, IntermediateField.fixingSubgroup_fixedField] at le;
    exact (mem t).mp (le ((fix t).mpr ht))
  · intro H; rw [← IsGalois.fixedField_fixingSubgroup ℚ⟮(x : L)⟯];
    apply IntermediateField.fixedField_le; intro g hg;
    have eq : τ (α g) = g := α.symm_apply_apply g; rw [← eq] at hg ⊢;
    exact (mem _).mpr (H _ ((fix _).mp hg))

private lemma at7 (i : Fin 4) : fld i ≤ ℚ⟮(t7 : L)⟯ ↔ i = 0 := by
  rw [axial t7 7 78 rfl seven (by decide)];
  exact (by decide +kernel : ∀ j : Fin 4, (∀ t : U, t.val.val % 7 = 1 → χ j t = 1) ↔ j = 0) i

private lemma at13 (i : Fin 4) : fld i ≤ ℚ⟮(t13 : L)⟯ ↔ i = 1 := by
  rw [axial t13 13 14 rfl thirteen (by decide)];
  exact (by decide +kernel : ∀ j : Fin 4, (∀ t : U, t.val.val % 13 = 1 → χ j t = 1) ↔ j = 1) i

end DiagonalNinetyOne
open DiagonalNinetyOne NumberField IntermediateField Polynomial IsCyclotomicExtension

/-- **The four cubic subfields of the conductor-seven and conductor-thirteen compositum.**

Write $i,j$ for the discrete logarithms of a unit modulo $7$ and $13$ in bases $3$ and
$2$, reduced modulo $3$. For each of $i,j,i+j,i-j$, sum the powers of a primitive
ninety-first root over the kernel. The four sums generate distinct cubic fields, and
these are all the cubic subfields of the degree-nine compositum of the first two.
Only the first lies in the seventh cyclotomic field, and only the second lies in the
thirteenth. Multiplication of exponents translates the three periods by the value of
the corresponding character, so its kernel is precisely the stabilizer of each sum.

Source: Keith Conrad, [*Galois Groups of Cubics and Quartics*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cubicquartic.pdf#page=3),
Table 2, p. 3, supplies the two prime-conductor cubic examples;
[*Cyclotomic Extensions*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf#page=4),
Theorems 2.5 and 3.4, pp. 4 and 6–7, give the cyclotomic action and intersection results.
The four period fields and their stabilizers are derived here. -/
public theorem four_cubic_period_fields_conductor_ninety_one :
    let L := CyclotomicField 91 ℚ;
    let O := 𝓞 L
    let _ : NeZero ((91 : ℕ) : ℚ) := ⟨by norm_num⟩
    let _ : IsCyclotomicExtension { 91 } ℚ L := CyclotomicField.isCyclotomicExtension 91 ℚ
    let z : O := (zeta_spec 91 ℚ L).toInteger
    let I (a : ℕ) : ZMod 3 :=
      (![0, 0, 2, 1, 1, 2, 0] : Fin 7 → ZMod 3) ⟨a % 7, Nat.mod_lt _ (by decide)⟩
    let J (a : ℕ) : ZMod 3 :=
      (![0, 0, 1, 1, 2, 0, 2, 2, 0, 2, 1, 1, 0] : Fin 13 → ZMod 3)
        ⟨a % 13, Nat.mod_lt _ (by decide)⟩
    let char (i : Fin 4) (a : ℕ) : ZMod 3 :=
      (![I a, J a, I a + J a, I a - J a] : Fin 4 → ZMod 3) i
    let period (i : Fin 4) (j : Fin 3) :=
      ∑ u ∈ Finset.univ.filter (fun u : (ZMod 91)ˣ ↦ char i u.val.val = (j.val : ZMod 3)),
        z ^ u.val.val
    let F (i : Fin 4) := IntermediateField.adjoin ℚ ({(period i 0 : L)} : Set L)
    (∀ k : Fin 6, I (3 ^ k.val) = (k.val : ZMod 3)) ∧
      (∀ k : Fin 12, J (2 ^ k.val) = (k.val : ZMod 3)) ∧
        Function.Injective F ∧
          Module.finrank ℚ (↥(F 0 ⊔ F 1)) = 9 ∧
            (∀ M : IntermediateField ℚ L,
                M ≤ F 0 ⊔ F 1 ∧ Module.finrank ℚ M = 3 ↔ ∃ i, M = F i) ∧
              (∀ i,
                  Module.finrank ℚ (F i) = 3 ∧
                    (F i ≤ ℚ⟮((z ^ 78 : O) : L)⟯ ↔ i = 0) ∧
                      (F i ≤ ℚ⟮((z ^ 14 : O) : L)⟯ ↔ i = 1)) ∧
                ∀ i (t : (ZMod 91)ˣ),
                  let g :=
                    (autEquivPow L (cyclotomic.irreducible_rat (by decide : 0 < 91))).symm t
                  (RingOfIntegers.mapRingHom g.toRingHom (period i 0) = period i 0 ↔
                      char i t.val.val = 0) ∧
                    ∀ j : Fin 3,
                      RingOfIntegers.mapRingHom g.toRingHom (period i j) =
                        period i ⟨(char i t.val.val + (j.val : ZMod 3)).val, ZMod.val_lt _⟩ := by
  intro L' O' _ _ z' I J char period F
  have Pe : period = fun i j ↦ per i (c j) := by funext i j; exact (per_sum i (c j)).symm
  have Fe : F = fld := by
    funext i; change ℚ⟮((period i 0) : L)⟯ = fld i; rw [Pe];
    exact generates i
  rw [Fe, Pe, comp_eq];
  refine
    ⟨by decide +kernel, by decide +kernel, lines_dist, rkc, classify, fun i ↦
      ⟨rk i, at7 i, at13 i⟩, ?_⟩
  intro i t g; refine ⟨per_fix i t, ?_⟩; intro j;
  rw [show RingOfIntegers.mapRingHom g.toRingHom = σ t by rfl, per_shift];
  apply congrArg (per i);
  change (χ i t).toAdd + (j.val : ZMod 3) = ↑(((χ i t).toAdd + (j.val : ZMod 3)).val);
  exact (ZMod.natCast_zmod_val _).symm

/-- **Integral periods and splitting in the two mixed cubic fields of conductor ninety-one.**

For the character $i+j$, the period over its kernel has minimal polynomial
$T^3-T^2-30T+64$ and power index $2$. For $i-j$, the polynomial is $T^3-T^2-30T-27$
with index $3$. In each field the three conjugate periods are an integral basis. The
trace of a square is $61$, and the trace of a product of two different basis periods
is $-30$. For a prime not dividing $91$, the prime splits into three precisely when
the character vanishes; otherwise it stays prime. In particular, $17$ splits only for
$i+j$, and $11$ splits only for $i-j$.

Source: Keith Conrad, [*Galois Groups of Cubics and Quartics*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cubicquartic.pdf#page=3),
Table 2, p. 3, and [*Cyclotomic Extensions*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf#page=6),
Theorems 2.5 and 3.4, pp. 4 and 6–7. The mixed period polynomials, indices, trace forms
and splitting laws are derived here. -/
public theorem diagonal_cubic_period_indices_and_prime_decomposition :
    let L := CyclotomicField 91 ℚ;
    let O := 𝓞 L
    let _ : NeZero ((91 : ℕ) : ℚ) := ⟨by norm_num⟩
    let _ : IsCyclotomicExtension { 91 } ℚ L := CyclotomicField.isCyclotomicExtension 91 ℚ
    let z : O := (zeta_spec 91 ℚ L).toInteger
    let I (a : ℕ) : ZMod 3 :=
      (![0, 0, 2, 1, 1, 2, 0] : Fin 7 → ZMod 3) ⟨a % 7, Nat.mod_lt _ (by decide)⟩
    let J (a : ℕ) : ZMod 3 :=
      (![0, 0, 1, 1, 2, 0, 2, 2, 0, 2, 1, 1, 0] : Fin 13 → ZMod 3)
        ⟨a % 13, Nat.mod_lt _ (by decide)⟩
    let char (i : Fin 4) (a : ℕ) : ZMod 3 :=
      (![I a, J a, I a + J a, I a - J a] : Fin 4 → ZMod 3) i
    let period (i : Fin 4) (j : Fin 3) :=
      ∑ u ∈ Finset.univ.filter (fun u : (ZMod 91)ˣ ↦ char i u.val.val = (j.val : ZMod 3)),
        z ^ u.val.val
    let F (i : Fin 4) := IntermediateField.adjoin ℚ ({(period i 0 : L)} : Set L)
    ∀ b : Bool,
      let i : Fin 4 := if b then 2 else 3
      let T := ((F i).toSubalgebra.restrictScalars ℤ).comap (algebraMap O L).toIntAlgHom
      let ideal (p : ℕ) : Ideal (↥T) := Ideal.span {(p : ↥T)}
      let count (p : ℕ) := Nat.card (MaximalSpectrum ((↥T) ⧸ ideal p))
      minpoly ℚ ((period i 0) : L) =
          (if b then X ^ 3 - X ^ 2 - 30 * X + 64 else X ^ 3 - X ^ 2 - 30 * X - 27) ∧
        (∃ a : Fin 3 → T,
            (∀ j, (a j : O) = period i j) ∧
              Function.Bijective (fun v : Fin 3 → ℤ ↦ v 0 • a 0 + v 1 • a 1 + v 2 • a 2) ∧
                (Algebra.adjoin ℤ ({a 0} : Set (↥T))).toSubmodule.toAddSubgroup.index =
                  (if b then 2 else 3)) ∧
          (∃ a : Fin 3 → F i,
              (∀ j, (a j : L) = (period i j : L)) ∧
                ∀ j k, Algebra.trace ℚ (F i) (a j * a k) = (if j = k then 61 else -30)) ∧
            (∀ p : ℕ,
                p.Prime →
                  p.Coprime 91 →
                    IsReduced ((↥T) ⧸ ideal p) ∧
                      Nat.card ((↥T) ⧸ ideal p) = p ^ 3 ∧
                        count p = (if char i p = 0 then 3 else 1)) ∧
              count 17 = (if b then 3 else 1) ∧ count 11 = (if b then 1 else 3) := by
  intro L' O' _ _ z' I J char period F
  have Pe : period = fun i j ↦ per i (c j) := by funext i j; exact (per_sum i (c j)).symm
  have Fe : F = fld := by
    funext i; change ℚ⟮((period i 0) : L)⟯ = fld i; rw [Pe];
    exact generates i
  rw [Fe, Pe]; intro b i T' ip count
  refine ⟨minp b, ⟨et b, fun _ ↦ rfl, ?_, idx b⟩, ⟨ep b, fun _ ↦ rfl, gram b⟩, ?_, ?_, ?_⟩
  · exact
      (show (fun v : Fin 3 → ℤ ↦ v 0 • et b 0 + v 1 • et b 1 + v 2 • et b 2) = iso3 b from
          (_root_.funext (iso_sum b)).symm) ▸
        (iso3 b).bijective
  · intro p P D; let _ : Fact p.Prime := ⟨P⟩; have H := splitting b p D;
    change _ ∧ _ ∧ _ = (if char i p = 0 then 3 else 1); refine ⟨H.1, H.2.1, H.2.2.trans ?_⟩;
    congr 1; apply propext
    have m : (ZMod.unitOfCoprime p D).val.val = p % 91 := ZMod.val_natCast _ _
    change (char i (ZMod.unitOfCoprime p D).val.val = 0) ↔ _; rw [m];
    have e7 : (p % 91) % 7 = p % 7 := Nat.mod_mod_of_dvd _ (by decide);
    have e13 : (p % 91) % 13 = p % 13 := Nat.mod_mod_of_dvd _ (by decide);
    have H7 : I (p % 91) = I p :=
      congrArg (![0, 0, 2, 1, 1, 2, 0] : Fin 7 → ZMod 3)
        (Fin.ext e7 :
          (⟨(p % 91) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) =
            ⟨p % 7, Nat.mod_lt _ (by decide)⟩)
    have H13 : J (p % 91) = J p :=
      congrArg (![0, 0, 1, 1, 2, 0, 2, 2, 0, 2, 1, 1, 0] : Fin 13 → ZMod 3)
        (Fin.ext e13 :
          (⟨(p % 91) % 13, Nat.mod_lt _ (by decide)⟩ : Fin 13) =
            ⟨p % 13, Nat.mod_lt _ (by decide)⟩)
    dsimp only [char]; rw [H7, H13]
  · let _ : Fact (Nat.Prime 17) := ⟨by decide⟩; have h := (splitting b 17 (by decide)).2.2;
    change count 17 = _ at h; rw [h]; cases b <;> decide +kernel
  · let _ : Fact (Nat.Prime 11) := ⟨by decide⟩; have h := (splitting b 11 (by decide)).2.2;
    change count 11 = _ at h; rw [h]; cases b <;> decide +kernel

end MetaMathlibExt
