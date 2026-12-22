/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic

/-! # Quaternion Sylow subgroups at powers of three -/

namespace MetaMathlibExt
open Subgroup Matrix MulAction
open scoped MatrixGroups Pointwise
private instance twoPrime : Fact (Nat.Prime 2) :=
  ⟨by decide⟩

private lemma restrictBij {G H : Type*} [Group G] [Group H] [Finite G] (f : G →* H) (k : ℕ)
    (K : Nat.card f.ker = 3 ^ k) (P : Sylow 2 G) : Function.Bijective (f.subgroupMap P) := by
  let D := f.subgroupMap P;
  refine
    ⟨(MonoidHom.ker_eq_bot_iff D).mp ((D.ker.eq_bot_iff_card).mpr ?_),
      f.subgroupMap_surjective P⟩
  obtain ⟨s, S⟩ := IsPGroup.iff_card.mp P.isPGroup
  have C : Nat.card D.ker ∣ 3 ^ k := by
    rw [← K, ← Subgroup.card_map_of_injective (K := D.ker) P.1.subtype_injective];
    apply Subgroup.card_dvd_of_le; rintro _ ⟨x, h, rfl⟩;
    exact congrArg Subtype.val (show D x = 1 from h)
  apply
    Nat.eq_one_of_dvd_coprimes ((show Nat.Coprime 2 3 by decide).pow_left s |>.pow_right k) _
      C
  rw [← S]; exact D.ker.card_subgroup_dvd_card

private lemma kerNorm {G H : Type*} [Group G] [Group H] [Finite G] (f : G →* H) (k : ℕ)
    (K : Nat.card f.ker = 3 ^ k) (P : Sylow 2 G) (g : G) (h : g ∈ f.ker) :
    g ∈ normalizer (P : Set G) ↔ g ∈ centralizer (P : Set G) := by
  constructor
  · intro N; apply mem_centralizer_iff.mpr; intro x X
    have L := (mem_normalizer_iff.mp N x).mp X
    have E : g * x * g⁻¹ = x := by
      have I := (restrictBij f k K P).1;
      apply congrArg Subtype.val (I (a₁ := ⟨g * x * g⁻¹, L⟩) (a₂ := ⟨x, X⟩) ?_);
      apply Subtype.ext; change f (g * x * g⁻¹) = f x;
      rw [map_mul, map_mul, map_inv, (show f g = 1 from h)]; simp
    exact (eq_mul_of_mul_inv_eq E).symm
  · exact fun x ↦ centralizer_le_normalizer _ x

private abbrev lev3 (k : ℕ) :=
  3 ^ (k + 1)

private abbrev R (k : ℕ) :=
  ZMod (lev3 k)

private abbrev red3 (k : ℕ) :=
  ZMod.castHom (show 3 ∣ lev3 k from dvd_pow_self _ (by omega)) (ZMod 3)

private abbrev mat (R : Type*) :=
  Matrix (Fin 2) (Fin 2) R

private lemma unitDown (k : ℕ) (a : R k) (A : red3 k a ≠ 0) : IsUnit a := by
  have h : ¬3 ∣ a.val := by
    intro D; apply A; rw [← ZMod.natCast_zmod_val a, map_natCast];
    exact (ZMod.natCast_eq_zero_iff ..).mpr D
  rw [← ZMod.natCast_zmod_val a]; apply (ZMod.isUnit_iff_coprime ..).mpr;
  exact (show Nat.Prime 3 by decide).coprime_pow_of_not_dvd h

private abbrev I0 : mat (ZMod 3) :=
  !![0, -1; 1, 0]

private abbrev J0 : mat (ZMod 3) :=
  !![1, 1; 1, -1]

private lemma scalarFromComm (k : ℕ) (g i j : mat (R k)) (I : i.map (red3 k) = I0)
    (J : j.map (red3 k) = J0) (C : g * i = i * g) (D : g * j = j * g) :
    g = Matrix.scalar (Fin 2) (g 0 0) := by
  let π := red3 k
  have ci (a b : Fin 2) := congrFun (congrFun I a) b;
  have cj (a b : Fin 2) := congrFun (congrFun J a) b
  let h := i 0 1 * (j 1 1 - j 0 0) - j 0 1 * (i 1 1 - i 0 0)
  have unit : IsUnit h :=
    unitDown k h
      (by
        change π (i 0 1 * (j 1 1 - j 0 0) - j 0 1 * (i 1 1 - i 0 0)) ≠ 0;
        rw [map_sub, map_mul, map_sub, map_mul, map_sub];
        simp only [show π (i 0 1) = -1 from ci 0 1, show π (i 1 1) = 0 from ci 1 1,
          show π (i 0 0) = 0 from ci 0 0, show π (j 0 1) = 1 from cj 0 1,
          show π (j 1 1) = -1 from cj 1 1, show π (j 0 0) = 1 from cj 0 0];
        decide)
  have iu : IsUnit (i 0 1) := unitDown k _ (by rw [show π (i 0 1) = -1 from ci 0 1]; decide)
  have A := congrFun (congrFun C 0) 1; have B := congrFun (congrFun D 0) 1;
  have E := congrFun (congrFun C 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at A B E
  have z : g 0 1 = 0 := by
    apply unit.mul_right_cancel; dsimp [h];
    linear_combination (i 0 1) * B - (j 0 1) * A
  rw [z] at A E; have d : g 1 1 = g 0 0 := by apply iu.mul_right_cancel; linear_combination -A
  have w : g 1 0 = 0 := by apply iu.mul_right_cancel; linear_combination -E
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.scalar_apply, d, w, z]

private abbrev qm (g : QuaternionGroup 2) : mat (ZMod 3) :=
  match g with
  | .a i => ![1, I0, -1, -I0] ⟨i.val, i.val_lt⟩
  | .xa i => J0 * ![1, I0, -1, -I0] ⟨i.val, i.val_lt⟩

private lemma qprod : ∀ g h : QuaternionGroup 2, qm (g * h) = qm g * qm h := by decide +kernel

private lemma qdet : ∀ g : QuaternionGroup 2, (qm g).det = 1 := by decide +kernel

private def qrep : QuaternionGroup 2 →* SL(2, ZMod 3)
    where
  toFun g := ⟨qm g, qdet g⟩
  map_one' := Subtype.ext rfl
  map_mul' g h := Subtype.ext (qprod g h)

private lemma qinj : Function.Injective qrep := by
  intro g h H;
  exact
    (by decide +kernel : ∀ x y : QuaternionGroup 2, qm x = qm y → x = y) g h
      (congrArg Subtype.val H)

private lemma qnormal : qrep.range.Normal := by
  constructor; rintro _ ⟨g, rfl⟩ a
  obtain ⟨h, H⟩ :=
    (by decide +kernel :
        ∀ (a b c d : ZMod 3),
          a * d - b * c = 1 →
            ∀ g : QuaternionGroup 2,
              ∃ h : QuaternionGroup 2, qm h * !![a, b; c, d] = !![a, b; c, d] * qm g)
      (a 0 0) (a 0 1) (a 1 0) (a 1 1) ((det_fin_two _).symm.trans a.property) g
  use h; apply (eq_mul_inv_iff_mul_eq).mpr; apply Subtype.ext;
  change qm h * a.val = a.val * qm g
  have E : a.val = !![a 0 0, a 0 1; a 1 0, a 1 1] := by
    ext i j;
    fin_cases i <;> fin_cases j <;> rfl
  conv_lhs => rhs; rw [E]
  conv_rhs => lhs; rw [E]
  exact H

private lemma conjSyl {G : Type*} [Group G] (g : G) (P : Sylow 2 G) :
    (g • P).toSubgroup = P.toSubgroup.map (MulAut.conj g).toMonoidHom := by
  rw [Sylow.smul_def, Sylow.pointwise_smul_def, Subgroup.pointwise_smul_def]; rfl

private lemma normalImage {G H : Type*} [Group G] [Group H] [Finite G] (f : G →* H)
    (sur : Function.Surjective f) (P : Sylow 2 G) :
    (normalizer (P : Set G)).map f = normalizer (P.map f : Set H) := by
  apply le_antisymm (P.toSubgroup.le_normalizer_map f); intro a N; obtain ⟨y, rfl⟩ := sur a
  let S := (P.map f).comap f; have H₁ : P.toSubgroup ≤ S := fun x h ↦ ⟨x, h, rfl⟩
  have H₂ : (y • P).toSubgroup ≤ S := by
    rw [conjSyl]; rintro _ ⟨x, h, rfl⟩;
    change f (y * x * y⁻¹) ∈ P.map f; rw [map_mul, map_mul, map_inv];
    exact (mem_normalizer_iff.mp N (f x)).mp (H₁ h)
  obtain ⟨z, Z⟩ := exists_smul_eq S ((y • P).subtype H₂) (P.subtype H₁)
  have zz : (z.val * y) • P = P := by
    apply Sylow.ext; rw [mul_smul, conjSyl];
    have E := congrArg (fun t : Sylow 2 S ↦ t.toSubgroup.map S.subtype) Z
    rw [conjSyl, Sylow.coe_subtype, Sylow.coe_subtype, Subgroup.map_map] at E
    have M (a : Subgroup G) (h : a ≤ S) : (a.subgroupOf S).map S.subtype = a := by
      rw [subgroupOf_map_subtype, inf_eq_left.mpr h]
    rw [M _ H₁] at E; rw [← M _ H₂, Subgroup.map_map]; exact E
  obtain ⟨x, X, E⟩ := (show f z.val ∈ P.map f from z.property)
  refine
    ⟨x⁻¹ * (z.val * y), (normalizer _).mul_mem ((normalizer _).inv_mem (le_normalizer X)) ?_,
      ?_⟩
  · change z.val * y ∈ normalizer (P : Set G); rw [← P.stabilizer_eq_normalizer]; exact zz
  · rw [map_mul, map_mul, map_inv, E, inv_mul_cancel_left]

private abbrev GL3 :=
  GL (Fin 2) (ZMod 3)

private abbrev SL3 :=
  SL(2, ZMod 3)

private lemma baseCards : Nat.card SL3 = 24 ∧ Nat.card GL3 = 48 := by
  rw [Matrix.card_SL_field, Matrix.card_GL_field]; norm_num [Fin.prod_univ_two, ZMod.card]

private noncomputable def qSyl : Sylow 2 SL3 :=
  have card : Nat.card qrep.range = 8 :=
    (Nat.card_congr (MonoidHom.ofInjective qinj).symm.toEquiv).trans
      (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card])
  have idx := qrep.range.index_mul_card;
  have i : ¬2 ∣ qrep.range.index := by rw [baseCards.1, card] at idx; omega
  (IsPGroup.iff_card.mpr (show ∃ s, Nat.card qrep.range = 2 ^ s from ⟨3, card⟩)).toSylow i

private lemma qAll (P : Sylow 2 SL3) : P = qSyl := by
  let uni := qSyl.unique_of_normal qnormal; exact (uni.uniq P).trans (uni.uniq qSyl).symm

private abbrev glQ :=
  qrep.range.map SpecialLinearGroup.toGL

private lemma qNormalGL : glQ.Normal := by
  constructor; rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩ a
  have qt :
    ∀ (a b c d : ZMod 3),
      a * d - b * c ≠ 0 →
        ∀ g : QuaternionGroup 2,
          ∃ h : QuaternionGroup 2, qm h * !![a, b; c, d] = !![a, b; c, d] * qm g :=
    by decide +kernel
  have det : a.val 0 0 * a.val 1 1 - a.val 0 1 * a.val 1 0 ≠ 0 := by
    rw [← det_fin_two];
    exact (Matrix.isUnit_iff_isUnit_det _ |>.mp a.isUnit).ne_zero
  obtain ⟨h, H⟩ := qt _ _ _ _ det g; refine ⟨qrep h, ⟨h, rfl⟩, ?_⟩;
  apply eq_mul_inv_iff_mul_eq.mpr; apply Units.ext; change qm h * a.val = a.val * qm g
  have E : a.val = !![a.val 0 0, a.val 0 1; a.val 1 0, a.val 1 1] := by
    ext i j;
    fin_cases i <;> fin_cases j <;> rfl
  conv_lhs => rhs; rw [E]
  conv_rhs => lhs; rw [E]
  exact H

private def stable : Subgroup GL3
    where
  carrier := {g | g.val * I0 = I0 * g.val ∨ g.val * I0 = -I0 * g.val}
  one_mem' := Or.inl (by simp)
  mul_mem' := by
    intro a b A B;
    rcases A with A | A <;> rcases B with B | B <;>
            change
              a.val * b.val * I0 = I0 * (a.val * b.val) ∨
                a.val * b.val * I0 = -I0 * (a.val * b.val) <;>
          rw [mul_assoc, B] <;>
        simp only [← mul_assoc, mul_neg, neg_mul, A, neg_neg] <;>
      tauto
  inv_mem' := by
    intro a A; let v := (a⁻¹ : GL3).val; have l : v * a.val = 1 := a.inv_val;
    have r : a.val * v = 1 := a.val_inv
    rcases A with E | E
    · left; change v * I0 = I0 * v
      have H := congrArg (fun t : mat (ZMod 3) ↦ v * t * v) E
      change v * (a.val * I0) * v = v * (I0 * a.val) * v at H;
      rw [← mul_assoc v a.val, l, one_mul, mul_assoc _ _ v, mul_assoc _ _ v, r, mul_one] at H;
      exact H.symm
    · right; change v * I0 = -I0 * v
      have H := congrArg (fun t : mat (ZMod 3) ↦ v * t * v) E
      change v * (a.val * I0) * v = v * (-I0 * a.val) * v at H;
      rw [← mul_assoc v a.val, l, one_mul, mul_assoc _ _ v, mul_assoc _ _ v, r, mul_one,
        mul_neg] at H;
      rw [neg_mul, H, neg_neg]

private abbrev tuple :=
  ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3

private def tupleMat (x : tuple) : mat (ZMod 3) :=
  !![x.1, x.2.1; x.2.2.1, x.2.2.2]

private def baseEntries (g : GL3) : tuple :=
  (g.val 0 0, g.val 0 1, g.val 1 0, g.val 1 1)

private lemma tupleEntries (g : GL3) : tupleMat (baseEntries g) = g.val := by
  ext i j;
  fin_cases i <;> fin_cases j <;> rfl

private def good (g : mat (ZMod 3)) : Prop :=
  g.det ≠ 0 ∧ (g * I0 = I0 * g ∨ g * I0 = -I0 * g)

private lemma stableCard : Nat.card stable = 16 := by
  classical
  let s := {x : tuple | good (tupleMat x)};
  let f (x : stable) : s :=
    ⟨baseEntries x.val, by
      dsimp [s, good]; rw [tupleEntries];
      exact ⟨((Matrix.isUnit_iff_isUnit_det _).mp x.val.isUnit).ne_zero, x.property⟩⟩
  let t :=
    (Finset.univ : Finset tuple).filter
      (fun x ↦
        (tupleMat x).det ≠ 0 ∧
          (tupleMat x * I0 = I0 * tupleMat x ∨ tupleMat x * I0 = -I0 * tupleMat x))
  have eq : Nat.card s = 16 := by
    rw [show s = (t : Set tuple) by ext x; simp [s, t, good]]; change Nat.card ↥t = _;
    rw [Nat.card_eq_fintype_card, Fintype.card_coe];
    exact
      (by decide +kernel :
        ((Finset.univ : Finset tuple).filter
              (fun x ↦
                (tupleMat x).det ≠ 0 ∧
                  (tupleMat x * I0 = I0 * tupleMat x ∨
                    tupleMat x * I0 = -I0 * tupleMat x))).card =
          16)
  rw [← eq]; apply Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro a b h; apply Subtype.ext; apply Units.ext;
    rw [← tupleEntries, ← tupleEntries b.val];
    exact congrArg tupleMat (congrArg Subtype.val h)
  · rintro ⟨x, H⟩; let a := GeneralLinearGroup.mkOfDetNeZero (tupleMat x) H.1;
    exact ⟨⟨a, H.2⟩, Subtype.ext (by rcases x with ⟨a, b, c, d⟩; rfl)⟩

private noncomputable def gSyl : Sylow 2 GL3 :=
  (IsPGroup.iff_card.mpr (show ∃ s, Nat.card stable = 2 ^ s from ⟨4, stableCard⟩)).toSylow
    (by have h := stable.index_mul_card; rw [stableCard, baseCards.2] at h; omega)

private lemma gCount : Nat.card (Sylow 2 GL3) = 3 := by
  have idx : stable.index = 3 := by
    have h := stable.index_mul_card;
    rw [stableCard, baseCards.2] at h; omega
  have d : Nat.card (Sylow 2 GL3) ∣ 3 :=
    (gSyl.card_dvd_index).trans (show stable.index ∣ 3 from dvd_of_eq idx)
  rcases (Nat.dvd_prime (by decide)).mp d with h | h
  · let U : Subsingleton (Sylow 2 GL3) := (Nat.card_eq_one_iff_unique.mp h).1
    have N : stable.Normal :=
      (show gSyl.toSubgroup.Normal from Sylow.normal_of_subsingleton gSyl)
    let x : GL3 := GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by decide +kernel)
    let y : GL3 := GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, -1] (by decide +kernel)
    have Y : y ∈ stable := Or.inr (by decide +kernel)
    have Z := N.conj_mem y Y x;
    have bad : x * y * x⁻¹ ∉ stable := by change ¬(_ = _ ∨ _ = _); decide +kernel
    exact False.elim (bad Z)
  · exact h

private lemma lifts {a b : ℕ} (A : 0 < a) (B : 0 < b) (u : ZMod a) :
    ({x : ZMod (a * b) | ZMod.castHom (dvd_mul_right a b) (ZMod a) x = u}).ncard = b := by
  let na : NeZero a := ⟨A.ne'⟩; let nab : NeZero (a * b) := ⟨(Nat.mul_pos A B).ne'⟩
  let f (i : Fin b) : ZMod (a * b) := ((u.val + a * i.val : ℕ) : ZMod (a * b))
  have fv (i : Fin b) : (f i).val = u.val + a * i.val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]; have h := u.val_lt;
    have t := Nat.mul_le_mul_left a (show i.val + 1 ≤ b from i.isLt); rw [Nat.mul_succ] at t;
    omega
  have inj : Function.Injective f := by
    intro i j H; have t := congrArg ZMod.val H;
    rw [fv, fv] at t; apply Fin.ext; exact Nat.eq_of_mul_eq_mul_left A (Nat.add_left_cancel t)
  have ran :
    Set.range f = {x : ZMod (a * b) | ZMod.castHom (dvd_mul_right a b) (ZMod a) x = u} := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; change ZMod.castHom _ _ ((u.val + a * i.val : ℕ) : ZMod (a * b)) = u;
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val]
    · intro h; change ZMod.castHom _ _ x = u at h; have E := congrArg ZMod.val h;
      rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.val_natCast] at E
      have bound : x.val / a < b :=
        (Nat.div_lt_iff_lt_mul A).mpr (by simpa only [mul_comm b a] using x.val_lt)
      refine ⟨⟨x.val / a, bound⟩, ZMod.val_injective _ ?_⟩; rw [fv, ← E];
      exact Nat.mod_add_div ..
  rw [← ran, ← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofInjective f inj).symm,
    Nat.card_fin]

private abbrev glred (k : ℕ) : GL (Fin 2) (R k) →* GL3 :=
  GeneralLinearGroup.map (red3 k)

private abbrev slred (k : ℕ) : SL(2, R k) →* SL3 :=
  SpecialLinearGroup.map (red3 k)

private lemma entryCount (k : ℕ) (b : ZMod 3) :
    Nat.card { x : R k // red3 k x = b } = 3 ^ k := by
  have aux (n : ℕ) (h : n = 3 * 3 ^ k) (v : 3 ∣ n) :
    {x : ZMod n | ZMod.castHom v (ZMod 3) x = b}.ncard = 3 ^ k := by
    subst n;
    exact lifts (by decide) (by positivity) b
  exact aux _ (_root_.pow_succ' ..) _

private lemma glLifts (k : ℕ) (a : GL3) :
    Nat.card { g : GL (Fin 2) (R k) // glred k g = a } = 3 ^ (4 * k) := by
  let L := (i j : Fin 2) → { x : R k // red3 k x = a.val i j };
  let F (g : { g // glred k g = a }) : L := fun i j ↦
    ⟨g.val.val i j, congrArg (fun g : GL3 ↦ g.val i j) g.property⟩
  have onto : Function.Surjective F := by
    intro v; let M : mat (R k) := fun i j ↦ (v i j).val;
    have E : M.map (red3 k) = a.val := by ext i j; exact (v i j).property
    have r : red3 k M.det ≠ 0 := by
      rw [(red3 k).map_det]; change (M.map _).det ≠ 0; rw [E];
      exact ((Matrix.isUnit_iff_isUnit_det _).mp a.isUnit).ne_zero
    let h := (Matrix.isUnit_iff_isUnit_det M).mpr (unitDown k _ r); let g := h.unit
    have e : glred k g = a := by
      apply Units.ext; change g.val.map _ = a.val;
      rw [h.unit_spec, E]
    use ⟨g, e⟩; funext i j; apply Subtype.ext; exact congrFun (congrFun h.unit_spec i) j
  have inj : Function.Injective F := by
    intro x y EQ; apply Subtype.ext; apply Units.ext;
    ext i j; exact congrArg Subtype.val (congrFun (congrFun EQ i) j)
  rw [Nat.card_congr (Equiv.ofBijective F ⟨inj, onto⟩)]; dsimp only [L];
  simp only [Nat.card_pi, entryCount, Fin.prod_univ_two, ← pow_add]; congr 1; omega

private lemma surGL (k : ℕ) : Function.Surjective (glred k) := by
  intro a;
  have P := glLifts k a;
  have N : Nonempty { g // glred k g = a } :=
    Nat.card_pos_iff.mp (P ▸ (pow_pos (by decide) _)) |>.1;
  obtain ⟨g, G⟩ := N; exact ⟨g, G⟩

private lemma surSL (k : ℕ) : Function.Surjective (slred k) := by
  intro a; obtain ⟨g, G⟩ := surGL k (SpecialLinearGroup.toGL a)
  let u := GeneralLinearGroup.det g
  have detg : g.val.det = (u : R k) := rfl
  let b := !![(↑u⁻¹ : R k) * g.val 0 0, (↑u⁻¹ : R k) * g.val 0 1; g.val 1 0, g.val 1 1]
  have hb : b.det = 1 := by
    rw [Matrix.det_fin_two]; change _ * g.val 0 0 * g.val 1 1 - _ * g.val 0 1 * g.val 1 0 = _
    calc
      _ = (↑u⁻¹ : R k) * g.val.det := by rw [Matrix.det_fin_two]; ring
      _ = 1 := by rw [detg, Units.inv_mul]
  have entries (i j : Fin 2) : red3 k (g.val i j) = a i j :=
    congrArg (fun y : GL3 ↦ y.val i j) G
  have unitred : red3 k (↑u : R k) = 1 := by
    change red3 k g.val.det = 1;
    rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, entries, entries, entries, entries, ←
      Matrix.det_fin_two, a.property]
  have invred : red3 k (↑u⁻¹ : R k) = 1 := by
    have e := congrArg (red3 k) u.inv_val;
    rw [map_mul, unitred, mul_one, map_one] at e; exact e
  refine ⟨⟨b, hb⟩, Subtype.ext ?_⟩; ext i j; change red3 k (b i j) = a i j;
  fin_cases i <;> fin_cases j <;> simp [b, map_mul, invred, entries]

private lemma towerCards (k : ℕ) :
    Nat.card (glred k).ker = 3 ^ (4 * k) ∧
      Nat.card (GL (Fin 2) (R k)) = 48 * 3 ^ (4 * k) ∧
        Nat.card (SL(2, R k)) = 24 * 3 ^ (3 * k) ∧ Nat.card (slred k).ker = 3 ^ (3 * k) := by
  have K : Nat.card (glred k).ker = 3 ^ (4 * k) := glLifts k 1
  have C := Subgroup.card_ker_mul_card_of_surjective (surGL k); rw [K, baseCards.2] at C
  have D := Matrix.card_SL_mul_card_units (n := Fin 2) (R := R k)
  have U : Nat.card (R k)ˣ = 3 ^ k * 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow_succ (by decide : Nat.Prime 3) k]
  rw [U, ← C] at D;
  have fact : (3 : ℕ) ^ (4 * k) = 3 ^ (3 * k) * 3 ^ k := by rw [← pow_add]; congr 1; omega
  have SC : Nat.card (SL(2, R k)) = 24 * 3 ^ (3 * k) := by
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3 ^ k * 2); rw [D, fact]; ring
  have F := Subgroup.card_ker_mul_card_of_surjective (surSL k); rw [baseCards.1, SC] at F
  exact
    ⟨K, by rw [← C, mul_comm], SC,
      Nat.eq_of_mul_eq_mul_right (by decide : 0 < 24) (F.trans (mul_comm ..))⟩

private lemma glScalar (k : ℕ) (P : Sylow 2 (GL (Fin 2) (R k))) (g : GL (Fin 2) (R k))
    (H : glred k g = 1) :
    g ∈ normalizer (P : Set _) ↔ ∃ a : R k, red3 k a = 1 ∧ g.val = Matrix.scalar (Fin 2) a := by
  rw [kerNorm _ _ (towerCards k).1 P g H]; constructor
  · intro h; let T := P.mapSurjective (surGL k); have normal : glQ.Normal := qNormalGL
    have pgroup : IsPGroup 2 glQ := qSyl.isPGroup.map SpecialLinearGroup.toGL
    have incl : glQ ≤ T := pgroup.le_sylow_of_normal T
    have lift (x : QuaternionGroup 2) :
      ∃ i ∈ P, glred k i = SpecialLinearGroup.toGL (qrep x) := incl ⟨_, ⟨x, rfl⟩, rfl⟩
    obtain ⟨i, I, E⟩ := lift (.a 1); obtain ⟨j, J, F⟩ := lift (.xa 0)
    have j0 : j.val.map (red3 k) = J0 := (congrArg Units.val F).trans (by decide +kernel)
    have i0 : i.val.map (red3 k) = I0 := congrArg Units.val E
    have IG := (mem_centralizer_iff.mp h i I).symm;
    have JG := (mem_centralizer_iff.mp h j J).symm
    exact
      ⟨g.val 0 0, congrArg (fun m : GL3 ↦ m.val 0 0) H,
        scalarFromComm k g.val i.val j.val i0 j0 (congrArg Units.val IG)
          (congrArg Units.val JG)⟩
  · rintro ⟨a, _, E⟩; apply mem_centralizer_iff.mpr; intro x _; apply Units.ext;
    change x.val * g.val = g.val * x.val; rw [E, Matrix.scalar_comm a (Commute.all _)]

private lemma slTrivial (k : ℕ) (P : Sylow 2 (SL(2, R k))) (g : SL(2, R k))
    (H : slred k g = 1) (N : g ∈ normalizer (P : Set _)) : g = 1 := by
  have central := (kerNorm _ _ (towerCards k).2.2.2 P g H).mp N
  have eq := qAll (P.mapSurjective (surSL k));
  have incl : qrep.range ≤ P.map (slred k) := (congrArg Sylow.toSubgroup eq).ge
  obtain ⟨i, I, E⟩ := incl (show qrep (.a 1) ∈ qrep.range from ⟨_, rfl⟩);
  obtain ⟨j, J, F⟩ := incl (show qrep (.xa 0) ∈ qrep.range from ⟨_, rfl⟩)
  have i0 : i.val.map (red3 k) = I0 := congrArg Subtype.val E
  have j0 : j.val.map (red3 k) = J0 := (congrArg Subtype.val F).trans (by decide +kernel)
  have Z :=
    scalarFromComm k g.val i.val j.val i0 j0
      (congrArg Subtype.val (mem_centralizer_iff.mp central i I).symm)
      (congrArg Subtype.val (mem_centralizer_iff.mp central j J).symm)
  let a := g 0 0; have D := g.property; rw [Z, Matrix.det_fin_two] at D;
  change a * a - 0 * 0 = 1 at D
  have eq1 : red3 k a = 1 := congrArg (fun m : SL3 ↦ m 0 0) H
  have u := unitDown k (a + 1) (by rw [map_add, map_one, eq1]; decide)
  have A : a = 1 := by apply u.mul_right_cancel; linear_combination D
  apply Subtype.ext; change g.val = 1; change g.val = Matrix.scalar (Fin 2) a at Z;
  rw [Z, A, map_one]

private lemma sizes (k : ℕ) :
    Nat.card (Sylow 2 (GL (Fin 2) (R k))) = 3 * 3 ^ (3 * k) ∧
      Nat.card (Sylow 2 (SL(2, R k))) = 3 ^ (3 * k) := by
  classical
  obtain ⟨GK, GC, SC, SK⟩ := towerCards k; let P : Sylow 2 (GL (Fin 2) (R k)) := default;
  let Q : Sylow 2 (SL(2, R k)) := default
  let K := normalizer (P : Set (GL (Fin 2) (R k)));
  let L := normalizer (Q : Set (SL(2, R k))); let f := (glred k).subgroupMap K;
  let g := (slred k).subgroupMap L
  have sk : Nat.card g.ker = 1 :=
    (Nat.card_eq_one_iff_unique).mpr
      ⟨⟨fun a b ↦ by
          apply Subtype.ext; apply Subtype.ext;
          exact
            (slTrivial k Q a.val.val (congrArg Subtype.val a.property) a.val.property).trans
              (slTrivial k Q b.val.val (congrArg Subtype.val b.property)
                  b.val.property).symm⟩,
        inferInstance⟩
  let C := { a : R k // red3 k a = 1 };
  let φ (u : f.ker) : C :=
    ⟨u.val.val.val 0 0, congrArg (fun y : K.map (glred k) ↦ y.val.val 0 0) u.property⟩
  have eq (u : f.ker) : u.val.val.val = Matrix.scalar (Fin 2) (φ u).val := by
    obtain ⟨a, _, A⟩ :=
      (glScalar k P u.val.val (congrArg Subtype.val u.property)).mp u.val.property
    have E : (φ u).val = a := congrArg (fun m : mat (R k) ↦ m 0 0) A; rw [E, A]
  have bij : Function.Bijective φ := by
    constructor
    · intro x y E; apply Subtype.ext; apply Subtype.ext; apply Units.ext; rw [eq x, eq y, E]
    · intro c; let u := (unitDown k c.val (by rw [c.property]; decide)).unit;
      let x := GeneralLinearGroup.scalar (Fin 2) u
      have X : x.val = Matrix.scalar (Fin 2) c.val := by
        rw [GeneralLinearGroup.coe_scalar, IsUnit.unit_spec]
      have E : glred k x = 1 := by
        apply Units.ext; ext i j; change red3 k (x.val i j) = _;
        rw [X]; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, c.property]
      have M := (glScalar k P x E).mpr ⟨_, c.property, X⟩
      refine ⟨⟨⟨x, M⟩, Subtype.ext E⟩, Subtype.ext ?_⟩; change x.val 0 0 = c.val; rw [X]; rfl
  have gk := (Nat.card_congr (Equiv.ofBijective φ bij)).trans (entryCount k 1)
  have GS := Subgroup.card_ker_mul_card_of_surjective ((glred k).subgroupMap_surjective K)
  have SS := Subgroup.card_ker_mul_card_of_surjective ((slred k).subgroupMap_surjective L)
  have a := (P.mapSurjective (surGL k)).card_eq_index_normalizer; rw [gCount] at a;
  change 3 = (normalizer (P.map (glred k) : Set GL3)).index at a
  have b := (normalizer (P.map (glred k) : Set GL3)).index_mul_card;
  rw [← a, baseCards.2] at b
  have d : Nat.card (normalizer (P.map (glred k) : Set GL3)) = 16 := by omega
  have e : normalizer (Q.map (slred k) : Set SL3) = ⊤ := by
    have E := congrArg Sylow.toSubgroup (qAll (Q.mapSurjective (surSL k)));
    change Q.map (slred k) = qrep.range at E; rw [E]; exact normalizer_eq_top_iff.mpr qnormal
  rw [gk, normalImage _ (surGL k) P, d] at GS;
  rw [sk, normalImage _ (surSL k) Q, e, card_top, baseCards.1, one_mul] at SS
  have A := K.index_mul_card; have B := L.index_mul_card; rw [← GS, GC] at A;
  rw [← SS, SC] at B
  constructor
  · rw [P.card_eq_index_normalizer];
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3 ^ k * 16);
    rw [A, show 3 ^ (4 * k) = 3 ^ (3 * k) * 3 ^ k by rw [← pow_add]; congr 1; omega]; ring
  · rw [Q.card_eq_index_normalizer];
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 24) (B.trans (mul_comm ..))

private noncomputable def qIso (k : ℕ) (Q : Sylow 2 (SL(2, R k))) :
    Q.toSubgroup ≃* QuaternionGroup 2 :=
  (MulEquiv.ofBijective _ (restrictBij _ _ (towerCards k).2.2.2 Q)).trans
    ((MulEquiv.subgroupCongr
          (congrArg Sylow.toSubgroup (qAll (Q.mapSurjective (surSL k))))).trans
      (MonoidHom.ofInjective qinj).symm)

private lemma orderP (k : ℕ) (P : Sylow 2 (GL (Fin 2) (R k))) : Nat.card P.toSubgroup = 16 := by
  have eq :=
    Nat.card_congr (MulEquiv.ofBijective _ (restrictBij _ _ (towerCards k).1 P)).toEquiv
  have d := (P.mapSurjective (surGL k)).card_eq_multiplicity; rw [baseCards.2] at d
  exact eq.trans (d.trans (by decide +kernel))

private lemma intersection (k : ℕ) (P : Sylow 2 (GL (Fin 2) (R k))) :
    ∃ Q : Sylow 2 (SL(2, R k)), P.comap SpecialLinearGroup.toGL = Q.toSubgroup := by
  let C := P.comap SpecialLinearGroup.toGL;
  let d := GeneralLinearGroup.det.comp P.toSubgroup.subtype
  have K : Nat.card d.ker ≤ Nat.card C := by
    let f (a : d.ker) : C :=
      ⟨⟨a.val.val.val, congrArg Units.val a.property⟩, by
        apply
          (show
              SpecialLinearGroup.toGL
                  (⟨a.val.val.val, congrArg Units.val a.property⟩ : SL(2, R k)) =
                a.val.val
              from Units.ext rfl) ▸
            a.val.property⟩
    apply Nat.card_le_card_of_injective f; intro a b h; apply Subtype.ext; apply Subtype.ext;
    apply Units.ext; exact congrArg (fun c : C ↦ c.val.val) h
  have U : Nat.card (R k)ˣ = 3 ^ k * 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow_succ (by decide : Nat.Prime 3) k]
  have d1 := d.range.card_subgroup_dvd_card; rw [U] at d1;
  have S := Subgroup.card_ker_mul_card_range d;
  change Nat.card d.ker * Nat.card d.range = Nat.card P.toSubgroup at S; rw [orderP] at S
  have d2 : Nat.card d.range ∣ 16 := ⟨_, S.symm.trans (mul_comm ..)⟩
  have cop : (8 : ℕ).Coprime (3 ^ k) := (by decide : Nat.Coprime 8 3).pow_right _
  have D := Nat.dvd_gcd d2 d1;
  rw [show 16 = 8 * 2 by decide, Nat.gcd_mul_right, Nat.Coprime.gcd_eq_one cop, one_mul] at D
  have H : 8 ≤ Nat.card d.ker := by
    have l := Nat.le_of_dvd (by decide : 0 < 2) D;
    have m := Nat.mul_le_mul_left (Nat.card d.ker) l; rw [S] at m; omega
  have Cg : IsPGroup 2 C :=
    P.isPGroup.comap_of_injective SpecialLinearGroup.toGL SpecialLinearGroup.toGL_injective
  obtain ⟨Q, L⟩ := Cg.exists_le_sylow; use Q; apply Subgroup.eq_of_le_of_card_ge L
  have size : Nat.card Q.toSubgroup = 8 :=
    (Nat.card_congr (qIso k Q).toEquiv).trans
      (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card])
  rw [size]; exact H.trans K

private lemma conjugates {G H : Type*} [Group G] [Group H] (f : G →* H) (g : G)
    (P : Sylow 2 H) :
    ((f g • P).toSubgroup.comap f) = (P.comap f).map (MulAut.conj g).toMonoidHom := by
  rw [conjSyl]; ext x; constructor
  · rintro ⟨y, Y, E⟩; use g⁻¹ * x * g; constructor
    · change f (g⁻¹ * x * g) ∈ P; rw [map_mul, map_mul, map_inv];
      change f g * y * (f g)⁻¹ = f x at E;
      rw [← E, show (f g)⁻¹ * (f g * y * (f g)⁻¹) * f g = y by group]; exact Y
    · change g * (g⁻¹ * x * g) * g⁻¹ = x; group
  · rintro ⟨y, Y, rfl⟩; use f y; refine ⟨Y, ?_⟩; change f g * f y * (f g)⁻¹ = f (g * y * g⁻¹);
    rw [map_mul, map_mul, map_inv]

private lemma uniform (k : ℕ) :
    ∀ Q : Sylow 2 (SL(2, R k)),
      {P : Sylow 2 (GL (Fin 2) (R k)) |
            P.comap SpecialLinearGroup.toGL = Q.toSubgroup}.ncard =
        3 := by
  classical
  let t (P : Sylow 2 (GL (Fin 2) (R k))) := (intersection k P).choose
  have T (P) : P.comap SpecialLinearGroup.toGL = (t P).toSubgroup :=
    (intersection k P).choose_spec
  have equiv (g : SL(2, R k)) (P) : t (SpecialLinearGroup.toGL g • P) = g • t P := by
    apply Sylow.ext; rw [← T, conjugates, T, conjSyl]
  let F (Q : Sylow 2 (SL(2, R k))) := { P // t P = Q }
  have iso (Q S : Sylow 2 (SL(2, R k))) : Nonempty (F Q ≃ F S) := by
    obtain ⟨g, G⟩ := exists_smul_eq (SL(2, R k)) Q S
    exact
      ⟨{  toFun := fun p ↦ ⟨SpecialLinearGroup.toGL g • p.val, by rw [equiv, p.property, G]⟩
          invFun := fun p ↦
            ⟨SpecialLinearGroup.toGL g⁻¹ • p.val, by
              rw [equiv, p.property, ← G, inv_smul_smul]⟩
          left_inv := fun p ↦
            Subtype.ext
              (by
                change
                  SpecialLinearGroup.toGL g⁻¹ • (SpecialLinearGroup.toGL g • p.val) = p.val;
                rw [map_inv, inv_smul_smul])
          right_inv := fun p ↦
            Subtype.ext
              (by
                change
                  SpecialLinearGroup.toGL g • (SpecialLinearGroup.toGL g⁻¹ • p.val) = p.val;
                rw [map_inv, smul_inv_smul]) }⟩
  intro Q; have H := Nat.card_congr (Equiv.sigmaFiberEquiv t); rw [Nat.card_sigma] at H
  have E (s) : Nat.card (F s) = Nat.card (F Q) := Nat.card_congr (iso s Q).some
  change (∑ s, Nat.card (F s)) = _ at H;
  simp only [E, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card] at H
  rw [(sizes k).1, (sizes k).2] at H;
  have Z :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ (3 * k)) (H.trans (mul_comm ..))
  have eq :
    {P : Sylow 2 (GL (Fin 2) (R k)) | P.comap SpecialLinearGroup.toGL = Q.toSubgroup} =
      {P | t P = Q} :=
    by
    ext p; change p.comap SpecialLinearGroup.toGL = Q.toSubgroup ↔ t p = Q;
    rw [T, Sylow.ext_iff]
  rw [eq]; exact Z

/-- **Lifting quaternion Sylow subgroups through all powers of three.**
At level $3^{k+1}$ the special linear group has $3^{3k}$ quaternion Sylow 2-subgroups,
while the general linear group has $3·3^{3k}$ Sylow 2-subgroups of order sixteen.
Intersecting with the special linear group gives a Sylow subgroup there; every quaternion
subgroup occurs three times. Reduction modulo three is an isomorphism on each Sylow subgroup
onto its image. A matrix congruent to the identity that normalizes an ambient Sylow subgroup
is exactly a scalar congruent to one. In the determinant-one normalizer it is the identity.

Source: K. Conrad, [*Consequences of the Sylow Theorems*](https://kconrad.math.uconn.edu/blurbs/grouptheory/sylowapp.pdf),
Examples 5.7 and 8.4, pp. 8 and 16, for the groups over the field of three elements.
The counts, reduction isomorphisms and normalizer kernels throughout the tower are derived here. -/
public theorem lifting_quaternion_sylow_subgroups_through_all_powers_of_three (k : ℕ) :
    let R := ZMod (3 ^ (k + 1));
    let π := ZMod.castHom (show 3 ∣ 3 ^ (k + 1) from dvd_pow_self _ (by omega)) (ZMod 3)
    let f : GL (Fin 2) R →* GL (Fin 2) (ZMod 3) := Matrix.GeneralLinearGroup.map π
    let g : SL(2, R) →* SL(2, ZMod 3) := Matrix.SpecialLinearGroup.map π
    Nat.card (Sylow 2 (SL(2, R))) = 3 ^ (3 * k) ∧
      Nat.card (Sylow 2 (GL (Fin 2) R)) = 3 * 3 ^ (3 * k) ∧
        (∀ Q : Sylow 2 (SL(2, R)),
            Nonempty (Q.toSubgroup ≃* QuaternionGroup 2) ∧
              Function.Bijective (g.subgroupMap Q) ∧
                {P : Sylow 2 (GL (Fin 2) R) |
                        P.comap Matrix.SpecialLinearGroup.toGL = Q.toSubgroup}.ncard =
                    3 ∧
                  ∀ x ∈ Subgroup.normalizer (Q : Set (SL(2, R))), g x = 1 → x = 1) ∧
          (∀ P : Sylow 2 (GL (Fin 2) R),
            Nat.card P.toSubgroup = 16 ∧
              Function.Bijective (f.subgroupMap P) ∧
                (∃ Q : Sylow 2 (SL(2, R)),
                    P.comap Matrix.SpecialLinearGroup.toGL = Q.toSubgroup) ∧
                  ∀ x : GL (Fin 2) R,
                    f x = 1 →
                      (x ∈ Subgroup.normalizer (P : Set (GL (Fin 2) R)) ↔
                        ∃ a : R, π a = 1 ∧ x.val = Matrix.scalar (Fin 2) a)) := by
  intro R π f g; obtain ⟨A, B⟩ := sizes k; obtain ⟨C, _, _, D⟩ := towerCards k
  exact
    ⟨B, A, fun Q ↦
      ⟨⟨qIso k Q⟩, restrictBij g _ D Q, uniform k Q, fun x N E ↦ slTrivial k Q x E N⟩, fun P ↦
      ⟨orderP k P, restrictBij f _ C P, intersection k P, glScalar k P⟩⟩

end MetaMathlibExt
