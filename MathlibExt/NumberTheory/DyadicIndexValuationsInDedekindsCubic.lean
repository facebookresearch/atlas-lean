/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib

/-! # The index of a dyadic power order -/
namespace MetaMathlibExt
namespace DyadicCubicIndex
noncomputable section
open Finset Matrix
private def idx {A : Type*} [CommRing A] (b c : A) :=
  2 * b ^ 3 + b ^ 2 * c - b * c ^ 2 + 2 * c ^ 3

private abbrev R (h : ℕ) :=
  ZMod (2 ^ h)

private def par (h : ℕ) (x : R (h + 1)) : ZMod 2 :=
  ZMod.castHom (dvd_pow_self 2 (by omega : h + 1 ≠ 0)) _ x

private abbrev cls (h : ℕ) (u : ZMod 2) :=
  { x : R (h + 1) // par h x = u }

private lemma castpar (h : ℕ) (x : ℕ) : par h (x : R (h + 1)) = (x : ZMod 2) :=
  map_natCast ..

private def equi (h : ℕ) (u : ZMod 2) : cls h u ≃ Fin (2 ^ h) := by
  let m := 2 ^ h; have M : 0 < m := pow_pos (by decide) _;
  have E : 2 ^ (h + 1) = 2 * m := pow_succ' ..
  have C (x : R (h + 1)) : par h x = (x.val : ZMod 2) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, castpar]
  let f (x : cls h u) : Fin m :=
    ⟨x.val.val / 2,
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [← pow_succ]; exact x.val.val_lt)⟩
  let g (i : Fin m) : cls h u := by
    let a := 2 * i.val + u.val;
    have A : a < 2 ^ (h + 1) := by
      have U := u.val_lt; have I := i.isLt; dsimp [a]; rw [E];
      omega
    exact
      ⟨(a : R (h + 1)), by
        rw [castpar]; dsimp [a];
        rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul,
          zero_add, ZMod.natCast_zmod_val]⟩
  have G (i : Fin m) : (g i).val.val = 2 * i.val + u.val := by
    apply ZMod.val_natCast_of_lt;
    rw [E]; have U := u.val_lt; have I := i.isLt; omega
  refine ⟨f, g, ?_, ?_⟩
  · intro x; apply Subtype.ext; apply ZMod.val_injective; rw [G];
    have H := congrArg ZMod.val (x.prop); rw [C, ZMod.val_natCast] at H;
    change 2 * (x.val.val / 2) + u.val = x.val.val; rw [← H, Nat.div_add_mod]
  · intro i; apply Fin.ext; change (g i).val.val / 2 = i.val;
    rw [G, Nat.mul_add_div (by decide), Nat.div_eq_of_lt u.val_lt, add_zero]

private lemma unit {h : ℕ} {z : R (h + 1)} (H : par h z = 1) : IsUnit z := by
  have T : (z.val : ZMod 2) = 1 := by rw [← castpar h z.val, ZMod.natCast_zmod_val]; exact H
  rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_iff_coprime]; apply Nat.Coprime.pow_right;
  exact
    Nat.coprime_comm.mp
      (Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun D ↦ zero_ne_one (((ZMod.natCast_eq_zero_iff ..).mpr D).symm.trans T)))

private lemma mapI {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (b c : A) :
    f (idx b c) = idx (f b) (f c) := by simp [idx, map_ofNat]

private lemma evenIdx (h : ℕ) (b c : R (h + 1)) : par h (idx b c) = 0 := by
  rw [par, mapI];
  exact (by decide +kernel : ∀ b c : ZMod 2, idx b c = 0) _ _

private def part {h : ℕ} (b : R (h + 1)) (r : ZMod 2) (swap : Bool) : cls h r → cls h 0 :=
  fun c ↦ if swap then ⟨idx c.val b, evenIdx ..⟩ else ⟨idx b c.val, evenIdx ..⟩

private lemma row {h : ℕ} (b : R (h + 1)) (B : par h b = 1) (r : ZMod 2) (s : Bool) :
    Function.Bijective (part b r s) := by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).mpr; constructor
  · intro x y H; let a := x.val; let c := y.val;
    have T : a - c = 0 := by
      cases s
      · have E : idx b a = idx b c := congrArg Subtype.val H;
        let d := b ^ 2 - b * (a + c) + 2 * (a ^ 2 + a * c + c ^ 2);
        have D : par h d = 1 := by
          dsimp only [d, par];
          simp only [map_add, map_sub, map_mul, map_pow, map_ofNat];
          change
            (par h b) ^ 2 - (par h b) * (par h x.val + par h y.val) +
                2 * ((par h x.val) ^ 2 + par h x.val * par h y.val + (par h y.val) ^ 2) =
              1;
          rw [B, x.prop, y.prop];
          exact
            (by decide +kernel :
                ∀ r : ZMod 2, 1 ^ 2 - 1 * (r + r) + 2 * (r ^ 2 + r * r + r ^ 2) = 1)
              r
        apply (unit D).mul_right_cancel; rw [zero_mul]; dsimp [idx, d] at *;
        linear_combination E
      · have E : idx a b = idx c b := congrArg Subtype.val H;
        let d := 2 * (a ^ 2 + a * c + c ^ 2) + b * (a + c) - b ^ 2;
        have D : par h d = 1 := by
          dsimp only [d, par];
          simp only [map_add, map_sub, map_mul, map_pow, map_ofNat];
          change
            2 * ((par h x.val) ^ 2 + par h x.val * par h y.val + (par h y.val) ^ 2) +
                  (par h b) * (par h x.val + par h y.val) -
                (par h b) ^ 2 =
              1;
          rw [B, x.prop, y.prop];
          exact
            (by decide +kernel :
                ∀ r : ZMod 2, 2 * (r ^ 2 + r * r + r ^ 2) + 1 * (r + r) - 1 ^ 2 = 1)
              r
        apply (unit D).mul_right_cancel; rw [zero_mul]; dsimp [idx, d] at *;
        linear_combination E
    exact Subtype.ext (sub_eq_zero.mp T)
  · exact (Fintype.card_congr (equi h r)).trans (Fintype.card_congr (equi h 0)).symm

private def vset (h j : ℕ) :=
  (univ : Finset (R h)).filter (fun z ↦ 2 ^ j ∣ z.val ∧ ¬2 ^ (j + 1) ∣ z.val)

private def shell (h j : ℕ) :=
  (univ : Finset (R h × R h)).filter (fun z ↦ idx z.1 z.2 ∈ vset h j)

private lemma countVals (h j : ℕ) (J : j < h) : (vset h j).card = 2 ^ (h - j - 1) := by
  classical
  let k := h - j - 1; have hk : h = j + 1 + k := by dsimp [k]; omega
  let f (i : Fin (2 ^ k)) : R h := (2 ^ j * (2 * i.val + 1) : ℕ);
  have B (i : Fin (2 ^ k)) : 2 ^ j * (2 * i.val + 1) < 2 ^ h := by
    rw [hk, pow_add, pow_succ];
    have L := i.isLt; have P := pow_pos (by decide : 0 < 2) j;
    apply Nat.lt_of_lt_of_le _ (by ring_nf; exact le_rfl);
    nlinarith [Nat.mul_le_mul_left (2 ^ j) (show 2 * i.val + 2 ≤ 2 * 2 ^ k by omega)]
  have F (i : Fin (2 ^ k)) : (f i).val = 2 ^ j * (2 * i.val + 1) :=
    ZMod.val_natCast_of_lt (B i)
  let e : Fin (2 ^ k) ≃ ↥(vset h j) := by
    let g (i : Fin (2 ^ k)) : ↥(vset h j) :=
      ⟨f i,
        mem_filter.mpr
          ⟨mem_univ _, by
            rw [F]; constructor; · exact dvd_mul_right ..
            rw [pow_succ]; intro D;
            have L := (Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 2) j)).mp D; omega⟩⟩
    apply Equiv.ofBijective g; constructor;
    · intro a b H; apply Fin.ext; have q := congrArg (fun t : ↥(vset h j) ↦ t.val.val) H;
      change (f a).val = (f b).val at q; rw [F, F] at q;
      have T := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) j) q; omega
    rintro ⟨z, Z⟩; obtain ⟨_, ⟨n, A⟩, L⟩ := mem_filter.mp Z;
    have odd : ¬2 ∣ n := by intro d; apply L; rw [pow_succ, A]; exact Nat.mul_dvd_mul_left _ d
    have bound : n < 2 * 2 ^ k := by
      apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ j); rw [← A];
      have V := z.val_lt; exact lt_of_lt_of_eq V (by rw [hk, pow_add, pow_succ]; ring)
    have Jn : 2 * (n / 2) + 1 = n := by omega
    use ⟨n / 2, by omega⟩; apply Subtype.ext; apply ZMod.val_injective;
    change (f _).val = z.val; rw [F, A, Jn]
  have T := Fintype.card_congr e; simpa [Fintype.card_fin, Fintype.card_coe] using T.symm

private lemma inVal {h j : ℕ} (q : R h) :
    q ∈ vset h j ↔ 2 ^ j ∣ q.val ∧ ¬2 ^ (j + 1) ∣ q.val := by simp [vset]

private lemma parVal {h : ℕ} (q : R (h + 1)) : par h q = 0 ↔ 2 ∣ q.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val q, castpar]
  exact ZMod.natCast_eq_zero_iff ..

private abbrev block (h j : ℕ) (a b : ZMod 2) :=
  { z : cls h a × cls h b // idx z.1.val z.2.val ∈ vset (h + 1) j }

private def exactCls (h j : ℕ) :=
  { q : cls h 0 // q.val ∈ vset (h + 1) j }

private lemma cv (h j : ℕ) (J : j < h + 1) (P : 0 < j) :
    Nat.card (exactCls h j) = 2 ^ (h - j) := by
  let e : exactCls h j ≃ ↥(vset (h + 1) j) :=
    ⟨fun q ↦ ⟨q.val.val, q.prop⟩, fun q ↦
      ⟨⟨q.val, (parVal q.val).mpr ((dvd_pow_self 2 P.ne').trans ((inVal q.val).mp q.prop).1)⟩,
        q.prop⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, countVals _ _ J,
    show h + 1 - j - 1 = h - j by omega]

private lemma blockOdd (h j : ℕ) (J : j < h + 1) (P : 0 < j) (b : ZMod 2) (s : Bool) :
    Nat.card (if s then block h j b 1 else block h j 1 b) = 2 ^ h * 2 ^ (h - j) := by
  classical
  let W := { z : cls h 1 × cls h b // (part z.1.val b s z.2).val ∈ vset (h + 1) j }
  let rowE (x : cls h 1) := Equiv.ofBijective (part x.val b s) (row x.val x.prop b s)
  let f (z : W) : cls h 1 × exactCls h j := (z.val.1, ⟨rowE z.val.1 z.val.2, z.prop⟩)
  let e : W ≃ cls h 1 × exactCls h j :=
    ⟨f, fun z ↦
      ⟨(z.1, (rowE z.1).symm z.2.val), by
        change ((rowE z.1) ((rowE z.1).symm z.2.val)).val ∈ _; rw [Equiv.apply_symm_apply];
        exact z.2.prop⟩,
      fun z ↦ Subtype.ext (Prod.ext rfl ((rowE z.val.1).symm_apply_apply _)), fun z ↦
      Prod.ext rfl (Subtype.ext ((rowE z.1).apply_symm_apply _))⟩
  have E : Nat.card W = 2 ^ h * 2 ^ (h - j) := by
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_congr (equi h 1), Nat.card_fin, cv h j J P]
  cases s
  · exact E
  · refine (Nat.card_congr ?_).trans E;
    exact
      ⟨fun q ↦ ⟨(q.val.2, q.val.1), q.prop⟩, fun q ↦ ⟨(q.val.2, q.val.1), q.prop⟩, fun _ ↦
        rfl, fun _ ↦ rfl⟩

private lemma blockSum (h j : ℕ) :
    (shell (h + 1) j).card =
      Nat.card (block h j 0 0) + Nat.card (block h j 0 1) + Nat.card (block h j 1 0) +
        Nat.card (block h j 1 1) := by
  classical
  let e : ↥(shell (h + 1) j) ≃ Σ ab : ZMod 2 × ZMod 2, block h j ab.1 ab.2 :=
    ⟨fun z ↦
      ⟨(par h z.val.1, par h z.val.2),
        ⟨(⟨z.val.1, rfl⟩, ⟨z.val.2, rfl⟩), (mem_filter.mp z.prop).2⟩⟩,
      fun z ↦ ⟨(z.2.val.1.val, z.2.val.2.val), mem_filter.mpr ⟨mem_univ _, z.2.prop⟩⟩, fun _ ↦
      rfl, by
      rintro ⟨⟨a, b⟩, ⟨⟨⟨x, X⟩, ⟨y, Y⟩⟩, H⟩⟩; change par h x = a at X;
      change par h y = b at Y; subst a; subst b; rfl⟩
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_sigma,
    Fintype.sum_prod_type];
  change (∑ i : Fin 2, ∑ k : Fin 2, Nat.card (block h j i k)) = _;
  simp only [Fin.sum_univ_two]; exact (Nat.add_assoc _ _ _).symm

private def down (h : ℕ) : cls h 0 ≃ R h :=
  (equi h 0).trans
    ⟨fun z ↦ (z.val : R h), fun z ↦ ⟨z.val, z.val_lt⟩, fun z ↦
      Fin.ext (ZMod.val_natCast_of_lt z.isLt), ZMod.natCast_zmod_val⟩

private def evenEmb (h : ℕ) (x : R h) : R (h + 1) :=
  (2 * x.val : ℕ)

private lemma down_spec (h : ℕ) (x : cls h 0) : x.val = evenEmb h (down h x) := by
  apply ZMod.val_injective; have L := x.val.val_lt;
  have D : 2 ∣ x.val.val := (parVal _).mp x.prop
  change x.val.val = ((2 * (down h x).val : ℕ) : R (h + 1)).val
  have V : (down h x).val = x.val.val / 2 := ZMod.val_natCast_of_lt ((equi h 0 x).isLt)
  rw [V, ZMod.val_natCast_of_lt (by have H := Nat.mul_div_cancel' D; omega)];
  exact (Nat.mul_div_cancel' D).symm

private lemma ii (h : ℕ) (x y : R h) :
    idx (evenEmb h x) (evenEmb h y) = ((8 * (idx x y).val : ℕ) : R (h + 1)) := by
  let m := 2 ^ h; let n := 2 ^ (h + 1);
  have dv : 2 ^ h ∣ 2 ^ (h + 1) := pow_dvd_pow 2 (by omega); let f := ZMod.castHom dv (R h)
  let X : R (h + 1) := x.val; let Y : R (h + 1) := y.val;
  have E : f (idx X Y) = idx x y := by
    rw [mapI];
    change idx (f (x.val : R (h + 1))) (f (y.val : R (h + 1))) = _;
    rw [map_natCast, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  let U := idx X Y;
  have M : U.val ≡ (idx x y).val [MOD 2 ^ h] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp; rw [ZMod.natCast_zmod_val];
    change (U.val : R h) = idx x y;
    exact
      (show (U.val : R h) = f U by rw [← map_natCast f U.val, ZMod.natCast_zmod_val]).trans E
  have N := M.mul_left' 8;
  have ND : 2 ^ (h + 1) ∣ 8 * 2 ^ h := by
    rw [pow_succ'];
    exact Nat.mul_dvd_mul_right (by decide : 2 ∣ 8) _
  calc
    idx (evenEmb h x) (evenEmb h y) = 8 * U := by
      dsimp [evenEmb, U, X, Y, idx]; push_cast;
      ring
    _ = ((8 * U.val : ℕ) : R (h + 1)) := by push_cast; rw [ZMod.natCast_zmod_val]
    _ = _ := (ZMod.natCast_eq_natCast_iff ..).mpr (N.of_dvd ND)

private lemma evenLaw {h j : ℕ} (J : j < h + 1) (x y : R h) :
    idx (evenEmb h x) (evenEmb h y) ∈ vset (h + 1) j ↔ 3 ≤ j ∧ idx x y ∈ vset h (j - 3) := by
  rw [ii, inVal, inVal]; let w := (idx x y).val;
  have V : ((8 * w : ℕ) : R (h + 1)).val ≡ 8 * w [MOD 2 ^ (h + 1)] := by
    rw [ZMod.val_natCast]; exact Nat.mod_modEq ..
  rw [V.dvd_iff (pow_dvd_pow 2 (by omega : j ≤ h + 1)),
    V.dvd_iff (pow_dvd_pow 2 (by omega : j + 1 ≤ h + 1))];
  by_cases H : 3 ≤ j
  · obtain ⟨a, A⟩ := Nat.exists_eq_add_of_le H; rw [A];
    simp only [Nat.add_sub_cancel_left, show 3 ≤ 3 + a by omega, true_and,
      show 3 + a + 1 = 3 + (a + 1) by omega, pow_add];
    exact
      and_congr (Nat.mul_dvd_mul_iff_left (by decide : 0 < 8))
        (not_congr (Nat.mul_dvd_mul_iff_left (by decide : 0 < 8)))
  · apply iff_of_false _ (fun z ↦ H z.1); intro z; apply z.2;
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : j + 1 ≤ 3)) _

private lemma evenCount (h j : ℕ) (J : j < h + 1) :
    Nat.card (block h j 0 0) = if 3 ≤ j then (shell h (j - 3)).card else 0 := by
  classical
  by_cases H : 3 ≤ j
  · rw [ite_eq_left H, ← Fintype.card_coe, ← Nat.card_eq_fintype_card];
    let e := (down h).prodCongr (down h); apply Nat.card_congr; apply e.subtypeEquiv; intro z;
    change _ ↔ (_, _) ∈ shell h (j - 3); rw [shell, mem_filter];
    simp only [mem_univ, true_and];
    rw [down_spec h z.1, down_spec h z.2, evenLaw J, and_iff_right H]
  · rw [ite_eq_right H]; apply Nat.card_eq_zero.mpr; left; constructor; intro z;
    have V := z.prop; rw [down_spec h z.val.1, down_spec h z.val.2, evenLaw J] at V;
    exact H V.1

private lemma noOdd (h : ℕ) : (shell (h + 1) 0).card = 0 := by
  apply card_eq_zero.mpr;
  apply eq_empty_iff_forall_notMem.mpr; intro z H; have X := (inVal _).mp (mem_filter.mp H).2;
  exact X.2 ((parVal _).mp (evenIdx h z.1 z.2))

private lemma scaled (h j : ℕ) (J : j < h) (P : 0 < j) :
    (shell h j).card * 2 ^ (j + 2) = 3 * 2 ^ (2 * h) * (2 ^ ((j - 1) / 3 + 1) - 1) := by
  induction h generalizing j with
  | zero => omega
  | succ h ih =>
    have r := blockSum h j
    have T : Nat.card (block h j 0 1) = 2 ^ h * 2 ^ (h - j) := blockOdd h j J P 0 true
    have U : Nat.card (block h j 1 0) = 2 ^ h * 2 ^ (h - j) := blockOdd h j J P 0 false
    have V : Nat.card (block h j 1 1) = 2 ^ h * 2 ^ (h - j) := blockOdd h j J P 1 false
    rw [T, U, V, evenCount _ _ J] at r
    have E : 2 ^ h * 2 ^ (h - j) * 2 ^ (j + 2) = 2 ^ (2 * (h + 1)) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have PE : 3 * (2 ^ h * 2 ^ (h - j)) * 2 ^ (j + 2) = 3 * 2 ^ (2 * (h + 1)) := by
      rw [mul_assoc, E]
    rw [r, show ∀ (a b : ℕ), a + b + b + b = a + 3 * b by intros; ring, Nat.add_mul, PE]
    by_cases L : j ≤ 3
    · have V : (if 3 ≤ j then (shell h (j - 3)).card else 0) = 0 := by
        split_ifs with W
        · have j3 : j = 3 := by omega
          have h0 : 0 < h := by omega
          obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'; rw [j3]; exact noOdd n
        · rfl
      rw [V, zero_mul, zero_add, show (j - 1) / 3 = 0 by omega]; simp
    · have L' : 3 ≤ j := by omega
      have S := ih (j - 3) (by omega) (by omega);
      rw [ite_eq_left L', show j + 2 = (j - 3 + 2) + 3 by omega, pow_add, ← mul_assoc, S];
      have D : (j - 1) / 3 = (j - 3 - 1) / 3 + 1 := by omega
      rw [D, pow_succ 2 ((j - 3 - 1) / 3 + 1), show 2 * (h + 1) = 2 * h + 2 by omega,
        pow_add 2 (2 * h) 2];
      let z := 2 ^ ((j - 3 - 1) / 3 + 1); have Z : 1 ≤ z := Nat.one_le_pow _ _ (by decide);
      change
        3 * 2 ^ (2 * h) * (z - 1) * 8 + 3 * (2 ^ (2 * h) * 4) =
          3 * (2 ^ (2 * h) * 4) * (z * 2 - 1);
      obtain ⟨n, N⟩ := Nat.exists_eq_add_of_le Z;
      rw [N, show 1 + n - 1 = n by omega, show (1 + n) * 2 - 1 = 2 * n + 1 by omega]; ring

private lemma determinant {A : Type*} [CommRing A] (a b c : A) :
    (!![1, a, a ^ 2 - 8 * b * c - 2 * c ^ 2;
            0, b, 2 * a * b - b ^ 2 + 2 * b * c - 2 * c ^ 2;
            0, c, 2 * a * c + 2 * b ^ 2 + c ^ 2] :
          Matrix (Fin 3) (Fin 3) A).det =
      idx b c :=
  by simp [Matrix.det_fin_three, idx]; ring

end
end DyadicCubicIndex
open DyadicCubicIndex

/-- **Dyadic index valuations in Dedekind’s cubic.**

In the integral basis $1,\theta,\beta$ for $\theta^3+\theta^2-2\theta+8=0$ and
$2\beta=\theta^2+\theta$, write $z=a+b\theta+c\beta$. The relations are
$\theta^2=2\beta-\theta$, $\theta\beta=\theta-4$, $\beta^2=\beta-2\theta-2$.
They give the coordinates of $1,z,z^2$ and the index determinant
$F=2b^3+b^2c-bc^2+2c^3$, independently of $a$.
At precision $2^h$ for $h>0$ the determinant is always even. For $0<j<h$, the
fraction with valuation exactly $j$ is $3(2^{1+\lfloor(j-1)/3\rfloor}-1)/2^{j+2}$.
The complementary pairs have determinant zero modulo $2^h$.

Source: Brian Conrad, [A non-primitive ring of integers](https://math.stanford.edu/~conrad/154Page/handouts/nonprim.pdf),
Stanford Math 154, §2, supplies the basis data. The determinant and its distribution
at every dyadic precision are derived here. -/
public theorem dyadic_index_valuations_in_dedekinds_cubic :
    (∀ a b c : ℤ,
        (!![1, a, a ^ 2 - 8 * b * c - 2 * c ^ 2;
                0, b, 2 * a * b - b ^ 2 + 2 * b * c - 2 * c ^ 2;
                0, c, 2 * a * c + 2 * b ^ 2 + c ^ 2] :
              Matrix (Fin 3) (Fin 3) ℤ).det =
          2 * b ^ 3 + b ^ 2 * c - b * c ^ 2 + 2 * c ^ 3) ∧
      ∀ h j : ℕ,
        j < h →
          let s : Finset (ZMod (2 ^ h) × ZMod (2 ^ h)) :=
            Finset.univ.filter
              (fun z ↦
                let b := z.1;
                let c := z.2;
                let v := (2 * b ^ 3 + b ^ 2 * c - b * c ^ 2 + 2 * c ^ 3).val;
                2 ^ j ∣ v ∧ ¬2 ^ (j + 1) ∣ v)
          s.card * 2 ^ (j + 2) =
            (if j = 0 then 0 else 3 * 2 ^ (2 * h) * (2 ^ ((j - 1) / 3 + 1) - 1)) := by
  refine ⟨determinant, ?_⟩; intro h j J s;
  have E : s = shell h j := by ext z; simp [s, shell, inVal, idx]
  rw [E]; by_cases Z : j = 0
  · subst j; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0); rw [noOdd];
    simp
  · rw [ite_eq_right Z]; exact scaled h j J (Nat.pos_of_ne_zero Z)

end MetaMathlibExt
