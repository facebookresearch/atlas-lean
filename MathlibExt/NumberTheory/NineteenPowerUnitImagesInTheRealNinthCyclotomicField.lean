/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

/-! # The global unit image of the real ninth cyclotomic field at powers of nineteen -/

namespace MetaMathlibExt
namespace NineteenPowerUnits
open Polynomial
private abbrev m (n : ℕ) :=
  19 ^ (n + 1)

private abbrev h (n : ℕ) :=
  18 * 19 ^ n

private abbrev R (n : ℕ) :=
  ZMod (m n)

private abbrev U (n : ℕ) :=
  (R n)ˣ

private lemma card (n : ℕ) : Nat.card (U n) = h n := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ (by decide : Nat.Prime 19)];
  simp [h, mul_comm]

private noncomputable def g (n : ℕ) : U n :=
  ((ZMod.isUnit_iff_coprime 2 (m n)).mpr ((by decide : Nat.Coprime 2 19).pow_right _)).unit

private lemma gv (n : ℕ) : (g n).val = 2 :=
  rfl

private lemma red (l n : ℕ) (H : l ≤ n) : m l ∣ m n :=
  pow_dvd_pow _ (by omega)

private noncomputable abbrev down {l n : ℕ} (H : l ≤ n) :=
  Units.map (ZMod.castHom (red l n H) (R l)).toMonoidHom

private lemma down_g {l n : ℕ} (H : l ≤ n) : down H (g n) = g l := by
  apply Units.ext;
  change ZMod.castHom _ _ (2 : R n) = 2; rw [map_ofNat]

private lemma order_g (n : ℕ) : orderOf (g n) = h n := by
  have O : orderOf (2 : ZMod 19) = 18 :=
    (orderOf_eq_iff (by decide)).mpr
      ⟨by decide, by intro i hi hp; interval_cases i <;> decide⟩
  have A := orderOf_map_dvd (down (Nat.zero_le n)) (g n);
  rw [down_g, ← orderOf_units, gv] at A; change orderOf (2 : ZMod 19) ∣ _ at A; rw [O] at A
  have B := orderOf_pow_dvd (x := (g n).val) 18
  have G : (g n).val ^ 18 = 1 + (19 : ℕ) * (13797 : ℤ) := by rw [gv]; norm_num
  rw [G,
    ZMod.orderOf_one_add_mul_prime (n := n) (by decide : Nat.Prime 19) (by decide) (13797 : ℤ)
      (by decide),
    orderOf_units] at B
  apply Nat.dvd_antisymm (card n ▸ orderOf_dvd_natCard (g n));
  exact ((by decide : Nat.Coprime 18 19).pow_right n).mul_dvd_of_dvd_of_dvd A B

private lemma logExists (n : ℕ) (u : U n) : ∃ t : ℤ, (g n) ^ t = u := by
  apply Subgroup.mem_zpowers_iff.mp;
  rw [(Subgroup.zpowers (g n)).eq_top_of_card_eq (by rw [Nat.card_zpowers, order_g, card])];
  trivial

private lemma period (n : ℕ) (a b : ℤ) : g n ^ a = g n ^ b ↔ a ≡ b [ZMOD (h n : ℤ)] := by
  rw [zpow_eq_zpow_iff_modEq, order_g]

private noncomputable abbrev f : ℤ[X] :=
  X ^ 3 - 3 * X - 1

private abbrev O :=
  AdjoinRoot f

private abbrev poly (x : ℤ) :=
  x ^ 3 - 3 * x - 1

private lemma roots (n : ℕ) : ∃ r : ℤ, 361 ∣ r - 200 ∧ (19 : ℤ) ^ (n + 2) ∣ poly r := by
  induction n with
  | zero => exact ⟨200, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨r, ⟨a, A⟩, ⟨w, W⟩⟩ := ih; let q : ℤ := 19 ^ (n + 2); let d : ℤ := -8 * w;
    use r + q * d
    have Q : q = 361 * 19 ^ n := by dsimp [q]; ring
    constructor
    · use a + 19 ^ n * d; rw [Q]; linear_combination A
    · change 19 ^ (n + 2 + 1) ∣ _; rw [pow_succ]; change q * 19 ∣ _;
      have T : (19 : ℤ) ∣ w + d * (3 * r ^ 2 - 3) := by
        rw [show r = 200 + 361 * a by omega];
        dsimp [d]; use w * (-50525 - 182400 * a - 164616 * a ^ 2); ring
      obtain ⟨t, T⟩ := T; use t + 19 * 19 ^ n * (3 * r * d ^ 2 + q * d ^ 3);
      change poly r = q * w at W; dsimp only [poly] at W ⊢;
      linear_combination W + q * T + (q * d ^ 2 * (3 * r + q * d)) * Q

private abbrev rs {S : Type*} [CommRing S] (r : S) : Fin 3 → S :=
  ![r, r ^ 2 - r - 2, 2 - r ^ 2]

private lemma split {S : Type*} [CommRing S] (r : S) (H : r ^ 3 - 3 * r - 1 = 0) :
    (X ^ 3 - 3 * X - 1 : S[X]) = (X - C (rs r 0)) * (X - C (rs r 1)) * (X - C (rs r 2)) := by
  have C : (Polynomial.C r) ^ 3 - 3 * Polynomial.C r - 1 = (0 : S[X]) := by
    simpa [show Polynomial.C (3 : S) = (3 : S[X]) from map_ofNat _ _] using
      congrArg (Polynomial.C (R := S)) H
  simp [rs, show Polynomial.C (2 : S) = (2 : S[X]) from map_ofNat _ _];
  linear_combination (X * (Polynomial.C r - 1) - Polynomial.C r ^ 2 + Polynomial.C r + 1) * C

private lemma rootEq {S : Type*} [CommRing S] (r : S) (H : r ^ 3 - 3 * r - 1 = 0)
    (i : Fin 3) : rs r i ^ 3 - 3 * rs r i - 1 = 0 := by
  have C := congrArg (eval (rs r i)) (split r H); fin_cases i <;> simpa [rs] using C

private noncomputable def ev {S : Type*} [CommRing S] (r : S) (H : r ^ 3 - 3 * r - 1 = 0)
    (i : Fin 3) : O →+* S :=
  AdjoinRoot.lift (Int.castRingHom S) (rs r i) (by simpa [f] using rootEq r H i)

private noncomputable def α : Oˣ :=
  Units.mkOfMulEqOne (AdjoinRoot.root f) ((AdjoinRoot.root f) ^ 2 - 3)
    (by
      have E := AdjoinRoot.mk_self (f := f);
      simp only [f, map_sub, map_mul, map_pow, map_ofNat, AdjoinRoot.mk_X, map_one] at E;
      linear_combination E)

private noncomputable def β : Oˣ :=
  Units.mkOfMulEqOne (AdjoinRoot.root f + 1)
    (-(AdjoinRoot.root f) ^ 2 + AdjoinRoot.root f + 2)
    (by
      have E := AdjoinRoot.mk_self (f := f);
      simp only [f, map_sub, map_mul, map_pow, map_ofNat, AdjoinRoot.mk_X, map_one] at E;
      linear_combination -E)

private noncomputable abbrev E {S : Type*} [CommRing S] (r : S) (H : r ^ 3 - 3 * r - 1 = 0)
    (i : Fin 3) :=
  Units.map (ev r H i).toMonoidHom

private lemma ea {S : Type*} [CommRing S] (r : S) (H : r ^ 3 - 3 * r - 1 = 0) (i : Fin 3) :
    (E r H i α).val = rs r i :=
  AdjoinRoot.lift_root ..

private lemma eb {S : Type*} [CommRing S] (r : S) (H : r ^ 3 - 3 * r - 1 = 0) (i : Fin 3) :
    (E r H i β).val = rs r i + 1 := by
  change ev r H i (AdjoinRoot.root f + 1) = _;
  rw [map_add, map_one]; congr 1; exact AdjoinRoot.lift_root ..

private lemma monic : f.Monic := by
  have d : (3 * X + 1 : ℤ[X]).natDegree < 3 := by compute_degree!
  rw [show f = X ^ 3 - (3 * X + 1 : ℤ[X]) by dsimp [f]; ring];
  exact (monic_X_pow 3).sub_of_left (degree_lt_degree (by rwa [natDegree_X_pow]))

private lemma bound {S : Type*} [CommRing S] [Nontrivial S] (r : S)
    (H : r ^ 3 - 3 * r - 1 = 0) (u : Oˣ) :
    let a := fun i ↦ E r H i u
    a 0 * a 1 * a 2 = 1 ∨ a 0 * a 1 * a 2 = -1 := by
  obtain ⟨p, P⟩ := AdjoinRoot.mk_surjective u.val;
  obtain ⟨q, Q⟩ := AdjoinRoot.mk_surjective (u⁻¹).val
  have C : IsCoprime f p := by
    obtain ⟨l, L⟩ :=
      AdjoinRoot.mk_eq_zero.mp
        (show AdjoinRoot.mk f (1 - p * q) = 0 by
          rw [map_sub, map_one, map_mul, P, Q, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            sub_self]);
    exact ⟨l, q, by linear_combination -L⟩
  have T := Int.isUnit_iff.mp ((isUnit_resultant_iff_isCoprime monic).mpr C)
  let ι := Int.castRingHom S; let F := p.map ι; let l (i : Fin 3) := X - Polynomial.C (rs r i)
  have D (i : Fin 3) : (l i).natDegree = 1 := natDegree_X_sub_C _
  have D' : (l 0 * l 1).natDegree = 2 := by
    rw [(monic_X_sub_C _).natDegree_mul (monic_X_sub_C _), D, D]
  have dp : F.natDegree ≤ p.natDegree := natDegree_map_le
  have G : f.map ι = l 0 * l 1 * l 2 := by simpa [f, l, ι] using split r H
  have df : f.natDegree = 3 := by dsimp [f]; compute_degree!
  have Z : (l 0 * l 1 * l 2).resultant F 3 p.natDegree = ι (f.resultant p) := by
    rw [← G];
    exact df ▸ resultant_map_map f p f.natDegree p.natDegree ι
  have L₂ := resultant_mul_left (l 0 * l 1) (l 2) F p.natDegree dp
  have L₁ := resultant_mul_left (l 0) (l 1) F p.natDegree dp
  simp only [D', D] at L₂ L₁; rw [L₂, L₁] at Z
  have evx (i : Fin 3) : (E r H i u).val = F.eval (rs r i) := by
    change ev r H i u.val = _;
    rw [← P]; unfold ev; rw [AdjoinRoot.lift_mk]; exact (eval_map ..).symm
  change _ ∨ _; dsimp only; rcases T with T | T
  all_goals
    first
    | left; apply Units.ext; change (E r H 0 u).val * (E r H 1 u).val * (E r H 2 u).val = 1;
      rw [evx, evx, evx]; simpa only [l, resultant_X_sub_C_left _ _ _ dp, T, map_one] using Z
    | right; apply Units.ext; change (E r H 0 u).val * (E r H 1 u).val * (E r H 2 u).val = -1;
      rw [evx, evx, evx];
      simpa only [l, resultant_X_sub_C_left _ _ _ dp, T, map_neg, map_one] using Z

private abbrev lowA : Fin 3 → ℤ :=
  ![17, 15, 4]

private abbrev lowB : Fin 3 → ℤ :=
  ![12, 5, 10]

private abbrev highA : Fin 3 → ℤ :=
  ![125, 105, 112]

private abbrev highB : Fin 3 → ℤ :=
  ![66, 59, 46]

private lemma baseSign (s : Bool) (a b : ℤ)
    (H : ∀ i : Fin 3, (if s then 9 else 0) + lowA i * a + lowB i * b ≡ 0 [ZMOD 18]) :
    s = false ∧ (18 : ℤ) ∣ a ∧ (18 : ℤ) ∣ b := by
  have W (i : Fin 3) := (ZMod.intCast_eq_intCast_iff _ _ 18).mpr (H i)
  have C :
    ∀ (s : Bool) (a b : ZMod 18),
      (∀ i : Fin 3,
          (if s then 9 else 0) + (lowA i : ZMod 18) * a + (lowB i : ZMod 18) * b = 0) →
        s = false ∧ a = 0 ∧ b = 0 :=
    by decide +kernel
  obtain ⟨j, A, B⟩ :=
    C s a b
      (by
        intro i; have t := W i; push_cast at t;
        simpa only [Int.cast_ite, Int.cast_ofNat, Int.cast_zero] using t);
  exact
    ⟨j, (ZMod.intCast_zmod_eq_zero_iff_dvd a 18).mp A,
      (ZMod.intCast_zmod_eq_zero_iff_dvd b 18).mp B⟩

private def sg {G : Type*} [Neg G] [One G] (s : Bool) : G :=
  if s then -1 else 1

private noncomputable abbrev word (s : Bool) (a b : ℤ) : Oˣ :=
  sg s * α ^ a * β ^ b

private lemma mapS {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (s : Bool) :
    Units.map f.toMonoidHom (sg s) = sg s := by apply Units.ext; cases s <;> simp [sg]

private lemma cert {l : ℕ} (L : l ≤ 1) {r : ℤ} (D : (361 : ℤ) ∣ r - 200) (n : ℕ) (N : l ≤ n)
    (H : (r : R n) ^ 3 - 3 * r - 1 = 0) (i : Fin 3) :
    down N (E (r : R n) H i α) = g l ^ (if l = 0 then lowA i else highA i) ∧
      down N (E (r : R n) H i β) = g l ^ (if l = 0 then lowB i else highB i) := by
  let φ := ZMod.castHom (red l n N) (R l)
  have rz : φ (r : R n) = 200 := by
    rw [map_intCast]; have W : ((m l) : ℤ) ∣ 361 := by interval_cases l <;> decide
    have J : ((m l) : ℤ) ∣ 200 - r := by simpa only [← neg_sub r 200, dvd_neg] using W.trans D
    simpa only [Int.cast_ofNat] using (ZMod.intCast_eq_intCast_iff_dvd_sub r 200 (m l)).mpr J
  have F (i : Fin 3) : φ (rs (r : R n) i) = rs (200 : R l) i := by
    fin_cases i <;> simp [rs, rz, map_ofNat]
  have A : (down N (E (r : R n) H i α)).val = rs (200 : R l) i := by
    change φ (E _ _ _ α).val = _; rw [ea, F]
  have B : (down N (E (r : R n) H i β)).val = rs (200 : R l) i + 1 := by
    change φ (E _ _ _ β).val = _; rw [eb, map_add, map_one, F]
  constructor <;> apply Units.ext
  · rw [A];
    interval_cases l <;> fin_cases i <;> change _ = (2 : ZMod _) ^ (_ : ℕ) <;> decide +kernel
  · rw [B];
    interval_cases l <;> fin_cases i <;> change _ = (2 : ZMod _) ^ (_ : ℕ) <;> decide +kernel

private lemma wordker (n : ℕ) (r : ℤ) (D : 361 ∣ r - 200) (H : (r : R n) ^ 3 - 3 * r - 1 = 0)
    (s : Bool) (a b : ℤ) :
    (∀ i, E (r : R n) H i (word s a b) = 1) ↔ s = false ∧ (h n : ℤ) ∣ a ∧ (h n : ℤ) ∣ b := by
  choose L L' using fun i : Fin 3 ↦ logExists n (E (r : R n) H i α);
  choose T T' using fun i : Fin 3 ↦ logExists n (E (r : R n) H i β)
  have S (i : Fin 3) : E (r : R n) H i (word s a b) = sg s * (g n) ^ (L i * a + T i * b) := by
    simp only [word, map_mul, map_zpow, mapS, ← L', ← T', zpow_mul, zpow_add, mul_assoc]
  have C (l : ℕ) (K : l ≤ 1) (N : l ≤ n) (i : Fin 3) := cert K D n N H i
  have low (i : Fin 3) : L i ≡ lowA i [ZMOD 18] ∧ T i ≡ lowB i [ZMOD 18] := by
    have U := C 0 (by decide) (Nat.zero_le n) i;
    rw [← L', ← T', map_zpow, map_zpow, down_g] at U;
    exact ⟨(period ..).mp U.1, (period ..).mp U.2⟩
  constructor
  · intro W
    have J : sg (G := U 0) s = g 0 ^ (if s then (9 : ℤ) else 0) := by
      cases s <;> apply Units.ext <;> decide +kernel
    have K (i : Fin 3) := congrArg (down (Nat.zero_le n)) (W i)
    have k (i : Fin 3) : (if s then 9 else 0) + lowA i * a + lowB i * b ≡ 0 [ZMOD 18] := by
      have E := K i; rw [S, map_one, map_mul, mapS, J, map_zpow, down_g, ← zpow_add] at E;
      have M := (period 0 _ 0).mp (by simpa using E); have P := (low i).1.mul_right a;
      have Q := (low i).2.mul_right b; rw [add_assoc];
      exact
        ((P.add Q).add_left (if s then 9 else 0)).symm.trans (by simpa [add_assoc] using M)
    obtain ⟨rfl, A, B⟩ := baseSign s a b k
    have eq (i : Fin 3) : (h n : ℤ) ∣ L i * a + T i * b := by
      have E := W i; rw [S] at E;
      change 1 * _ = 1 at E; rw [one_mul] at E;
      exact (order_g n ▸ (orderOf_dvd_iff_zpow_eq_one.mpr E))
    have both : (19 : ℤ) ^ n ∣ a ∧ (19 : ℤ) ^ n ∣ b := by
      by_cases Z : n = 0
      · simp [Z]
      have N : 1 ≤ n := by omega
      have high (i : Fin 3) : L i ≡ highA i [ZMOD 19] ∧ T i ≡ highB i [ZMOD 19] := by
        have Q := C 1 (by decide) N i; rw [← L', ← T', map_zpow, map_zpow, down_g] at Q;
        exact
          ⟨((period 1 _ _).mp Q.1).of_dvd (by decide),
            ((period 1 _ _).mp Q.2).of_dvd (by decide)⟩
      let d := L 0 * T 1 - L 1 * T 0;
      have D : d ≡ 8 [ZMOD 19] :=
        (((high 0).1.mul (high 1).2).sub ((high 1).1.mul (high 0).2)).trans (by decide)
      obtain ⟨v, V⟩ := Int.modEq_iff_dvd.mp D;
      have cop : IsCoprime (19 : ℤ) d := ⟨-5 + 12 * v, 12, by linear_combination -12 * V⟩
      have dv : (19 : ℤ) ^ n ∣ (h n : ℤ) := ⟨18, by simp [h, mul_comm]⟩;
      obtain ⟨x, X⟩ := dv.trans (eq 0); obtain ⟨y, Y⟩ := dv.trans (eq 1)
      constructor <;> apply (cop.pow_left (m := n)).dvd_of_dvd_mul_left
      · use T 1 * x - T 0 * y; dsimp [d]; linear_combination T 1 * X - T 0 * Y
      · use L 0 * y - L 1 * x; dsimp [d]; linear_combination L 0 * Y - L 1 * X
    have C : IsCoprime (18 : ℤ) ((19 : ℤ) ^ n) :=
      (show IsCoprime (18 : ℤ) 19 from ⟨-1, 1, by decide⟩).pow_right
    exact
      ⟨rfl, by
        simpa only [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using C.mul_dvd A both.1,
        by
        simpa only [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using C.mul_dvd B both.2⟩
  · rintro ⟨rfl, ⟨x, rfl⟩, ⟨y, rfl⟩⟩ i; rw [S]; change 1 * _ = 1;
    rw [one_mul, ← orderOf_dvd_iff_zpow_eq_one, order_g]; use L i * x + T i * y; ring

private abbrev target (n : ℕ) : Set (Fin 3 → U n) :=
  {z | z 0 * z 1 * z 2 = 1 ∨ z 0 * z 1 * z 2 = -1}

private lemma distinctSign (n : ℕ) : (-1 : U n) ≠ 1 := by
  intro H; let φ := ZMod.castHom (red 0 n (Nat.zero_le n)) (R 0)
  have V := congrArg (fun u : U n ↦ φ u.val) H; change φ (-1) = φ 1 at V;
  rw [map_neg, map_one] at V; exact (by decide : (-1 : R 0) ≠ 1) V

private lemma targetSize (n : ℕ) : (target n).ncard = 2 * (h n) ^ 2 := by
  let t (v : Bool × U n × U n) : Fin 3 → U n := ![v.2.1, v.2.2, sg v.1 / (v.2.1 * v.2.2)]
  have EQ (v : Bool × U n × U n) : t v 0 * t v 1 * t v 2 = sg v.1 := by
    change (v.2.1 * v.2.2) * (sg v.1 / (v.2.1 * v.2.2)) = sg v.1;
    rw [mul_comm, div_mul_cancel]
  have S : Set.range t = target n := by
    ext z; constructor
    · rintro ⟨v, rfl⟩; change _ = _ ∨ _ = _; rw [EQ]; cases v.1 <;> simp [sg]
    · intro Z;
      obtain ⟨s, H⟩ : ∃ s : Bool, z 0 * z 1 * z 2 = sg s := by
        rcases Z with Z | Z
        · exact ⟨false, Z⟩
        · exact ⟨true, Z⟩
      use (s, z 0, z 1); funext i;
      fin_cases i <;>
        first
        | rfl
        | change sg s / (z 0 * z 1) = z 2; rw [← H, mul_div_cancel_left]
  have inj : Function.Injective t := by
    rintro ⟨s, a, b⟩ ⟨r, c, d⟩ H;
    have A : a = c := congrFun H 0; have B : b = d := congrFun H 1; subst c; subst d;
    have T : sg (G := U n) s = sg r :=
      (EQ _).symm.trans ((congrArg (fun z : Fin 3 → U n ↦ z 0 * z 1 * z 2) H).trans (EQ _));
    cases s <;> cases r <;>
      first
      | rfl
      | exact False.elim (distinctSign n T)
      | exact False.elim (distinctSign n T.symm)
  rw [← S, Set.ncard_range_of_injective inj, Nat.card_prod, Nat.card_prod, card];
  simp [pow_two]

private lemma divWord (s t : Bool) (a b c d : ℤ) :
    word s a b / word t c d = word (xor s t) (a - c) (b - d) := by
  cases s <;> cases t <;>
    simp [word, sg, zpow_sub, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

private lemma images (n : ℕ) (r : ℤ) (D : 361 ∣ r - 200) (H : (r : R n) ^ 3 - 3 * r - 1 = 0) :
    let e (u : Oˣ) (i : Fin 3) := E (r : R n) H i u
    Set.range e = target n ∧ (Set.range e).ncard = 2 * (h n) ^ 2 := by
  classical
  intro e
  let t (v : Bool × Fin (h n) × Fin (h n)) := e (word v.1 (v.2.1.val : ℤ) (v.2.2.val : ℤ))
  have inj : Function.Injective t := by
    rintro ⟨s, a, b⟩ ⟨t, c, d⟩ X
    have V (i : Fin 3) : E (r : R n) H i (word (xor s t) ((a : ℤ) - c) ((b : ℤ) - d)) = 1 :=
      by rw [← divWord, _root_.map_div, div_eq_one]; exact congrFun X i
    obtain ⟨S, A, B⟩ := (wordker n r D H _ _ _).mp V
    have T {a b : Fin (h n)} (H : (h n : ℤ) ∣ (a : ℤ) - b) : a = b :=
      Fin.ext ((Nat.modEq_iff_dvd.mpr H).eq_of_lt_of_lt b.isLt a.isLt).symm
    obtain rfl := T A; obtain rfl := T B; cases s <;> cases t <;> simp_all
  let _ : Fact (1 < m n) := ⟨by dsimp [m]; exact one_lt_pow₀ (by decide) (by omega)⟩
  have sub : Set.range e ⊆ target n := by rintro _ ⟨x, rfl⟩; exact bound _ H x
  have low : Set.range t ⊆ Set.range e := by rintro _ ⟨v, rfl⟩; exact ⟨_, rfl⟩
  have cardLow : (Set.range t).ncard = 2 * (h n) ^ 2 := by
    rw [Set.ncard_range_of_injective inj, Nat.card_prod, Nat.card_prod]; simp [pow_two]
  have eq : Set.range e = target n :=
    Set.eq_of_subset_of_ncard_le sub
      (by rw [targetSize, ← cardLow]; exact Set.ncard_le_ncard low)
  exact ⟨eq, eq ▸ targetSize n⟩

end NineteenPowerUnits
open NineteenPowerUnits Polynomial
/-- **The global unit image at all nineteen-power levels in the real ninth cyclotomic field.**

Write the integer ring as $\mathbb Z[t]$, where $t^3-3t-1=0$. At precision $19^{n+1}$,
the three evaluations at roots reducing to $10,12,16$ send the global units onto exactly the
triples of residue units whose product is $1$ or $-1$. Write $h=18\cdot19^n$. The image has
$2h^2$ elements. A signed product $\pm t^a(t+1)^b$ is in the kernel precisely when the sign
is positive and both exponents are divisible by $h$.

Source: Keith Conrad, [*Dirichlet’s Unit Theorem*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/unittheorem.pdf#page=18),
Example 5.10, p. 18 (the fundamental units). The congruence images and kernels are derived here. -/
public theorem nineteen_power_unit_images_in_the_real_ninth_cyclotomic_field (n : ℕ) :
    let f := (X ^ 3 - 3 * X - 1 : ℤ[X]);
    let B := AdjoinRoot f;
    let x := AdjoinRoot.root f
    let M := 19 ^ (n + 1);
    let h := 18 * 19 ^ n
    ∃ u v : Bˣ,
      u.val = x ∧
        v.val = x + 1 ∧
          ∃ r : ℤ,
            (361 : ℤ) ∣ r - 200 ∧
              ∃ e : Fin 3 → B →+* ZMod M,
                (fun i ↦ e i x) = ![(r : ZMod M), r ^ 2 - r - 2, 2 - r ^ 2] ∧
                  let ev (w : Bˣ) (i : Fin 3) := Units.map (e i).toMonoidHom w
                  Set.range ev = {z | z 0 * z 1 * z 2 = 1 ∨ z 0 * z 1 * z 2 = -1} ∧
                    (Set.range ev).ncard = 2 * h ^ 2 ∧
                      ∀ (s : Bool) (a b : ℤ),
                        ev ((if s then (-1 : Bˣ) else 1) * u ^ a * v ^ b) = 1 ↔
                          s = false ∧ (h : ℤ) ∣ a ∧ (h : ℤ) ∣ b := by
  obtain ⟨r, D, T⟩ := roots n;
  have H : (r : R n) ^ 3 - 3 * r - 1 = 0 := by
    have P : ((m n : ℕ) : ℤ) ∣ poly r := by
      rw [m, Nat.cast_pow, Nat.cast_ofNat];
      exact (pow_dvd_pow _ (by omega : n + 1 ≤ n + 2)).trans T
    simpa only [poly, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat,
      Int.cast_one] using (ZMod.intCast_zmod_eq_zero_iff_dvd (poly r) (m n)).mpr P
  refine
    ⟨α, β, rfl, rfl, r, D, ev (r : R n) H, ?_, (images n r D H).1, (images n r D H).2, ?_⟩
  · funext i; exact AdjoinRoot.lift_root ..
  · intro s a b; change (fun i ↦ E (r : R n) H i (word s a b)) = 1 ↔ _; rw [funext_iff];
    exact wordker n r D H s a b

end MetaMathlibExt
