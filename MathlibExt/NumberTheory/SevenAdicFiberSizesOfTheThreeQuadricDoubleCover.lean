/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Seven-adic sizes of fibers of a double cover of two quadrics
-/

namespace DoubleCoverSeven
open Finset
private lemma p7 : Nat.Prime 7 := by decide

private instance instCoverPrimeSeven : Fact (Nat.Prime 7) :=
  ⟨p7⟩

private def roots (k d : ℕ) : Finset (Fin (7 ^ k)) :=
  univ.filter fun x => x.val ^ 2 ≡ d [MOD 7 ^ k]

private lemma classCard (m n a : ℕ) (hm : 0 < m) :
    ((univ : Finset (Fin (n * m))).filter fun x => x.val ≡ a [MOD m]).card = n := by
  let r : Fin m := ⟨a % m, Nat.mod_lt _ hm⟩; let E := finProdFinEquiv (m := n) (n := m)
  have eq :
    ((univ : Finset (Fin (n * m))).filter fun x => x.val ≡ a [MOD m]) =
      ((univ : Finset (Fin n)) ×ˢ { r }).map E.toEmbedding := by
    ext y; rw [mem_filter, mem_map]; simp only [mem_univ, true_and]; constructor
    · intro h; let i : Fin n := ⟨y.val / m, (Nat.div_lt_iff_lt_mul hm).mpr y.isLt⟩
      refine ⟨(i, r), by simp, ?_⟩; apply Fin.ext; change a % m + m * (y.val / m) = y.val
      rw [← show y.val % m = a % m from h, Nat.mod_add_div]
    · rintro ⟨⟨i, j⟩, h, rfl⟩
      obtain rfl : j = r := mem_singleton.mp (mem_product.mp h).2
      change a % m + m * i.val ≡ a [MOD m]; simp [Nat.ModEq, Nat.add_mul_mod_self_left]
  rw [eq, card_map, card_product, card_univ, Fintype.card_fin, card_singleton, mul_one]

private lemma unitLift (d r k : ℕ) (hk : 0 < k) (hn : ¬7 ∣ r)
    (eq : r ^ 2 ≡ d [MOD 7 ^ k]) :
    ∃ r' : ℕ, r' ≡ r [MOD 7] ∧ r' ^ 2 ≡ d [MOD 7 ^ (k + 1)] := by
  have div : (7 : ℤ) ^ k ∣ (d : ℤ) - r ^ 2 := by
    simpa using Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr eq)
  obtain ⟨j, e⟩ := div
  let m : ℕ := 7 ^ k
  have dm : (7 : ℤ) ∣ (m : ℤ) := by exact_mod_cast (dvd_pow_self 7 hk.ne')
  have hz : (r : ZMod 7) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hn
  let b : ZMod 7 := (j : ZMod 7) / (2 * r)
  have a : (2 : ZMod 7) * r * b = j := by
    dsimp [b]
    rw [mul_comm (2 * (r : ZMod 7)), div_mul_cancel₀ _ (mul_ne_zero (by decide) hz)]
  have h : (7 : ℤ) ∣ j - 2 * r * b.val := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp; push_cast
    rw [ZMod.natCast_zmod_val, a, sub_self]
  obtain ⟨v, ev⟩ := h; obtain ⟨l, el⟩ := dm
  refine
    ⟨r + m * b.val,
      (show r + m * b.val ≡ r [MOD 7] from
        Nat.modEq_iff_dvd.mpr (by push_cast; rw [el]; exact ⟨-l * b.val, by ring⟩)),
      ?_⟩
  apply Int.natCast_modEq_iff.mp; apply Int.modEq_iff_dvd.mpr
  refine ⟨v - l * b.val ^ 2, ?_⟩; push_cast; change (d : ℤ) - r ^ 2 = (m : ℤ) * j at e
  change (d : ℤ) - (r + (m : ℤ) * b.val) ^ 2 = (m : ℤ) * 7 * _
  linear_combination e + (m : ℤ) * ev - (m : ℤ) * b.val ^ 2 * el

private lemma unitRoot (d k : ℕ) (hk : 0 < k) (h : d % 7 = 1 ∨ d % 7 = 2 ∨ d % 7 = 4) :
    ∃ r : ℕ, ¬7 ∣ r ∧ r ^ 2 ≡ d [MOD 7 ^ k] := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  induction j with
  | zero =>
    rcases h with h | h | h
    · exact ⟨1, by decide, by change 1 = d % 7; omega⟩
    · exact ⟨3, by decide, by change 2 = d % 7; omega⟩
    · exact ⟨2, by decide, by change 4 = d % 7; omega⟩
  | succ j ih =>
    obtain ⟨r, p, e⟩ := ih (by omega)
    obtain ⟨s, h, a⟩ := unitLift d r (j + 1) (by omega) p e
    exact ⟨s, by change s % 7 = r % 7 at h; omega, a⟩

private lemma twoClasses {m n : ℕ} (mp : 0 < m) (a b : ℕ) (sep : ¬a ≡ b [MOD m])
    (P : ℕ → Prop) [DecidablePred P] (h : ∀ x : ℕ, P x ↔ x ≡ a [MOD m] ∨ x ≡ b [MOD m]) :
    ((univ : Finset (Fin (n * m))).filter fun x => P x.val).card = 2 * n := by
  let C (r : ℕ) : Finset (Fin (n * m)) := univ.filter fun x => x.val ≡ r [MOD m]
  have d : Disjoint (C a) (C b) :=
    Finset.disjoint_left.mpr
      (fun _ u v => sep ((mem_filter.mp u).2.symm.trans (mem_filter.mp v).2))
  have e : ((univ : Finset (Fin (n * m))).filter fun x => P x.val) = C a ∪ C b := by
    ext x; simp [C, h]
  rw [e, card_union_of_disjoint d, show (C a).card = n from classCard m n a mp,
    show (C b).card = n from classCard m n b mp]
  omega

private lemma value7 {r x : ℤ} (u : ¬(7 : ℤ) ∣ r) (k : ℕ) :
    x ^ 2 ≡ r ^ 2 [ZMOD (7 : ℤ) ^ k] ↔
      x ≡ r [ZMOD (7 : ℤ) ^ k] ∨ x ≡ -r [ZMOD (7 : ℤ) ^ k] := by
  constructor
  · intro e
    have d : ((7 : ℤ) ^ k) ∣ (r - x) * (r + x) := by
      rw [show (r - x) * (r + x) = r ^ 2 - x ^ 2 by ring]; exact Int.modEq_iff_dvd.mp e
    have cop (b : ℤ) (z : ¬7 ∣ b) : IsCoprime ((7 : ℤ) ^ k) b :=
      IsCoprime.pow_left
        (Int.isCoprime_iff_gcd_eq_one.mpr
          (p7.coprime_iff_not_dvd.mpr (fun h => z (Int.natCast_dvd.mpr h))).gcd_eq_one)
    by_cases h : (7 : ℤ) ∣ r + x
    · right; have v : ¬(7 : ℤ) ∣ r - x := by omega
      have z := (cop _ v).dvd_of_dvd_mul_left d; apply Int.modEq_iff_dvd.mpr
      convert dvd_neg.mpr z using 1; ring
    · exact Or.inl (Int.modEq_iff_dvd.mpr ((cop _ h).dvd_of_dvd_mul_right d))
  · rintro (e | e)
    · exact e.pow 2
    · simpa using e.pow 2

private lemma signedClasses (m n : ℕ) (mp : 0 < m) (r : ℕ)
    (sep : ¬(r : ℤ) ≡ -r [ZMOD (m : ℤ)]) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ x : ℕ, P x ↔ (x : ℤ) ≡ r [ZMOD (m : ℤ)] ∨ (x : ℤ) ≡ -r [ZMOD (m : ℤ)]) :
    ((univ : Finset (Fin (n * m))).filter fun x => P x.val).card = 2 * n := by
  let v : ℕ := m - r % m
  have inv : (v : ℤ) ≡ -(r : ℤ) [ZMOD (m : ℤ)] := by
    dsimp [v]
    rw [Int.natCast_sub (Nat.mod_lt _ mp).le]
    have a := Int.natCast_modEq_iff.mpr (Nat.mod_modEq r m)
    have b : (m : ℤ) ≡ 0 [ZMOD (m : ℤ)] := Int.modEq_zero_iff_dvd.mpr dvd_rfl
    simpa using b.sub a
  apply
    twoClasses (m := m) (n := n) mp r v
      (fun z => sep ((Int.natCast_modEq_iff.mpr z).trans inv))
  intro x; rw [h]; apply or_congr Int.natCast_modEq_iff
  exact
    ⟨fun a => Int.natCast_modEq_iff.mp (a.trans inv.symm), fun a =>
      (Int.natCast_modEq_iff.mpr a).trans inv⟩

private lemma scaled (a b r : ℕ) (u : ¬7 ∣ r) :
    (roots (2 * a + b + 1) ((7 ^ a * r) ^ 2)).card = 2 * 7 ^ a := by
  let t : ℕ := 7 ^ a; let j : ℕ := 7 ^ (b + 1); have tn : 0 < t := pow_pos (by decide) _
  have jp : 0 < j := pow_pos (by decide) _
  have m : 7 ^ (2 * a + b + 1) = t * (t * j) := by
    dsimp [t, j]
    rw [show 2 * a + b + 1 = a + (a + (b + 1)) by omega, pow_add, pow_add]
  have sep : ¬((t * r : ℕ) : ℤ) ≡ -((t * r : ℕ) : ℤ) [ZMOD ((t * j : ℕ) : ℤ)] := by
    intro h; push_cast at h
    have c : (r : ℤ) ≡ -r [ZMOD (j : ℤ)] :=
      Int.ModEq.mul_left_cancel' (show (t : ℤ) ≠ 0 by exact_mod_cast tn.ne')
        (by simpa only [mul_neg] using h)
    have v :=
      c.of_dvd (show (7 : ℤ) ∣ (j : ℤ) by dsimp [j]; exact dvd_pow_self _ (by omega))
    change (r : ℤ) % 7 = (-r : ℤ) % 7 at v; omega
  unfold roots; rw [m]
  apply
    signedClasses (t * j) t (Nat.mul_pos tn jp) (t * r) sep
      (fun x => x ^ 2 ≡ (t * r) ^ 2 [MOD t * (t * j)])
  intro x
  have eqv :
    x ^ 2 ≡ (t * r) ^ 2 [MOD t * (t * j)] ↔ ∃ y : ℕ, x = t * y ∧ y ^ 2 ≡ r ^ 2 [MOD j] := by
    constructor
    · intro e; have z := e.of_dvd (show t ^ 2 ∣ t * (t * j) from ⟨j, by ring⟩)
      have d : t ^ 2 ∣ x ^ 2 :=
        Nat.modEq_zero_iff_dvd.mp
          (z.trans
            (Nat.modEq_zero_iff_dvd.mpr (by rw [mul_pow]; exact dvd_mul_right ..)))
      obtain ⟨y, hy⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp d
      refine ⟨y, hy, ?_⟩
      rw [hy, mul_pow, mul_pow, show t * (t * j) = t ^ 2 * j by
      ring] at e
      exact Nat.ModEq.mul_left_cancel' (pow_ne_zero _ tn.ne') e
    · rintro ⟨y, rfl, e⟩; rw [mul_pow, mul_pow, show t * (t * j) = t ^ 2 * j by
      ring]
      exact e.mul_left' _
  rw [eqv]; have u' : ¬(7 : ℤ) ∣ (r : ℤ) := by exact_mod_cast u
  have split (y : ℕ) :
    y ^ 2 ≡ r ^ 2 [MOD j] ↔ (y : ℤ) ≡ r [ZMOD (j : ℤ)] ∨ (y : ℤ) ≡ -r [ZMOD (j : ℤ)] := by
    rw [← Int.natCast_modEq_iff]; dsimp [j]; exact value7 u' _
  constructor
  · rintro ⟨y, rfl, e⟩
    rcases (split y).mp e with e | e <;>
      first
      | exact Or.inl (by push_cast; exact (e.mul_left' (c := (t : ℤ))))
      |
        exact
          Or.inr (by push_cast; simpa only [mul_neg] using (e.mul_left' (c := (t : ℤ))))
  · intro h
    have z : t ∣ x := by
      rw [← Int.natCast_dvd_natCast]
      rcases h with h | h <;>
                have c :=
                  h.of_dvd
                    (show (t : ℤ) ∣ ((t * j : ℕ) : ℤ) by
                      push_cast
                      exact dvd_mul_right ..) <;>
              apply Int.modEq_zero_iff_dvd.mp <;>
            apply c.trans <;>
          apply Int.modEq_zero_iff_dvd.mpr <;>
        simp [Nat.cast_mul]
    obtain ⟨y, rfl⟩ := z; refine ⟨y, rfl, (split y).mpr ?_⟩; push_cast at h
    rcases h with e | e
    · exact
        Or.inl (Int.ModEq.mul_left_cancel' (show (t : ℤ) ≠ 0 by exact_mod_cast tn.ne') e)
    · exact
        Or.inr
          (Int.ModEq.mul_left_cancel' (show (t : ℤ) ≠ 0 by exact_mod_cast tn.ne')
            (by simpa only [mul_neg] using e))

private lemma zeroSize (k : ℕ) : (roots k 0).card = 7 ^ (k / 2) := by
  let c : ℕ := (k + 1) / 2
  have e : 7 ^ k = 7 ^ (k / 2) * 7 ^ c := by rw [← pow_add]; congr 1; dsimp [c]; omega
  have crit (x : ℕ) : 7 ^ k ∣ x ^ 2 ↔ 7 ^ c ∣ x := by
    by_cases z : x = 0
    · simp [z]
    · rw [p7.pow_dvd_iff_le_factorization (pow_ne_zero 2 z),
        p7.pow_dvd_iff_le_factorization z, Nat.factorization_pow]
      simp only [Finsupp.smul_apply, smul_eq_mul]; dsimp [c]; omega
  unfold roots; simp only [Nat.modEq_zero_iff_dvd, crit]; rw [e]
  simpa only [Nat.modEq_zero_iff_dvd] using
    classCard (7 ^ c) (7 ^ (k / 2)) 0 (pow_pos (by decide) _)

private abbrev Res (k : ℕ) :=
  Fin (7 ^ k)

private def unitSq (d : ℕ) : Prop :=
  d % 7 = 1 ∨ d % 7 = 2 ∨ d % 7 = 4

private def layer (k a : ℕ) : Finset (Res k) :=
  univ.filter fun d =>
    d.val % (7 ^ (2 * a + 1)) = 7 ^ (2 * a) ∨
      d.val % (7 ^ (2 * a + 1)) = 2 * 7 ^ (2 * a) ∨
        d.val % (7 ^ (2 * a + 1)) = 4 * 7 ^ (2 * a)

private lemma eqRoots {k a b : ℕ} (e : a ≡ b [MOD 7 ^ k]) : roots k a = roots k b := by
  ext x; unfold roots; simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun z => z.trans e, fun z => z.trans e.symm⟩

private lemma layCard (k a : ℕ) (p : 2 * a < k) :
    (layer k a).card = 3 * 7 ^ (k - (2 * a + 1)) := by
  let t := 7 ^ (2 * a); let m := 7 ^ (2 * a + 1); let n := 7 ^ (k - (2 * a + 1))
  have eq : 7 ^ k = n * m := by dsimp [m, n]; rw [← pow_add, Nat.sub_add_cancel p]
  have tp : 0 < t := pow_pos (by decide) _; have m7 : m = t * 7 := pow_succ ..
  let C (s : ℕ) : Finset (Res k) := univ.filter fun x => x.val % m = s % m
  have card (s : ℕ) : (C s).card = n := by
    let G (N : ℕ) := ((univ : Finset (Fin N)).filter fun x => x.val % m = s % m).card
    change G (7 ^ k) = n; rw [eq]; exact classCard m n s (pow_pos (by decide) _)
  have sep {s v : ℕ} (h : s < m) (j : v < m) (ne : s ≠ v) : Disjoint (C s) (C v) :=
    Finset.disjoint_left.mpr
      (fun x u w =>
        ne
          (by
            have z := (mem_filter.mp u).2.symm.trans (mem_filter.mp w).2
            simpa only [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt j] using z))
  have t1 : t < m := by rw [m7]; omega
  have t2 : 2 * t < m := by rw [m7]; omega
  have t4 : 4 * t < m := by rw [m7]; omega
  have e : layer k a = C t ∪ (C (2 * t) ∪ C (4 * t)) := by
    ext x
    simp only [layer, C, mem_filter, mem_univ, true_and, mem_union, Nat.mod_eq_of_lt t1,
      Nat.mod_eq_of_lt t2, Nat.mod_eq_of_lt t4]
    rfl
  rw [e,
    card_union_of_disjoint
      (Finset.disjoint_union_right.mpr ⟨sep t1 t2 (by omega), sep t1 t4 (by omega)⟩),
    card_union_of_disjoint (sep t2 t4 (by omega)), card, card, card]
  omega

private lemma layerRoots {k a : ℕ} (p : 2 * a < k) (d : Res k) (h : d ∈ layer k a) :
    (roots k d.val).card = 2 * 7 ^ a := by
  let t := 7 ^ (2 * a); let m := 7 ^ (2 * a + 1)
  have tp : 0 < t := pow_pos (by decide) _; have eq : m = t * 7 := pow_succ ..
  have cond : d.val % m = t ∨ d.val % m = 2 * t ∨ d.val % m = 4 * t :=
    (mem_filter.mp h).2
  let v := d.val / t
  have divide : t * v = d.val := by
    apply Nat.mul_div_cancel'; have z := Nat.mod_add_div d.val m
    rcases cond with c | c | c <;> rw [c, eq] at z <;> rw [← z]
    · exact ⟨1 + 7 * (d.val / (t * 7)), by ring⟩
    · exact ⟨2 + 7 * (d.val / (t * 7)), by ring⟩
    · exact ⟨4 + 7 * (d.val / (t * 7)), by ring⟩
  have dv : v % 7 = 1 ∨ v % 7 = 2 ∨ v % 7 = 4 := by
    rw [← divide, eq, Nat.mul_mod_mul_left] at cond
    rcases cond with c | c | c <;>
      first
      | exact Or.inl (by nlinarith)
      | exact Or.inr (Or.inl (by nlinarith))
      | exact Or.inr (Or.inr (by nlinarith))
  let b := k - (2 * a + 1); have id : k = 2 * a + b + 1 := by dsimp [b]; omega
  obtain ⟨r, un, rt⟩ := unitRoot v (b + 1) (by omega) dv
  have g : ((7 ^ a * r) ^ 2) ≡ d.val [MOD 7 ^ k] := by
    rw [← divide, id, show 2 * a + b + 1 = 2 * a + (b + 1) by omega, pow_add, mul_pow, ←
      pow_mul, show a * 2 = 2 * a by
    omega]
    exact rt.mul_left' t
  rw [← eqRoots g]; have eqn := congrArg (fun n => (roots n ((7 ^ a * r) ^ 2)).card) id
  exact eqn.trans (scaled a b r un)

private lemma rootClass {k : ℕ} (d : Res k) (nz : d.val ≠ 0)
    (hit : (roots k d.val).Nonempty) : ∃ a : ℕ, 2 * a < k ∧ d ∈ layer k a := by
  obtain ⟨x, p⟩ := hit; have e : x.val ^ 2 ≡ d.val [MOD 7 ^ k] := (mem_filter.mp p).2
  have xn : x.val ≠ 0 := by
    intro z; rw [z, zero_pow (by decide : 2 ≠ 0)] at e
    change 0 % _ = d.val % _ at e; rw [Nat.mod_eq_of_lt d.isLt] at e; exact nz e.symm
  obtain ⟨a, r, unit, xr⟩ := Nat.exists_eq_pow_mul_and_not_dvd xn 7 (by decide)
  have lt : 2 * a < k := by
    by_contra! h
    have h1 : 7 ^ k ∣ x.val ^ 2 := by
      rw [xr, mul_pow, ← pow_mul, mul_comm a 2]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 7 h) _
    have z : 7 ^ k ∣ d.val :=
      Nat.modEq_zero_iff_dvd.mp (e.symm.trans (Nat.modEq_zero_iff_dvd.mpr h1))
    exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero nz) d.isLt) z
  let t := 7 ^ (2 * a)
  have v := e.of_dvd (Nat.pow_dvd_pow 7 (show 2 * a + 1 ≤ k by omega))
  rw [xr, mul_pow, ← pow_mul, mul_comm a 2, pow_succ] at v
  change (t * r ^ 2) % (t * 7) = d.val % (t * 7) at v; rw [Nat.mul_mod_mul_left] at v
  have sq : r ^ 2 % 7 = 1 ∨ r ^ 2 % 7 = 2 ∨ r ^ 2 % 7 = 4 := by
    let u : Fin 7 := ⟨r % 7, by omega⟩
    have z :=
      (by decide :
          ∀ u : Fin 7,
            u.val ≠ 0 → u.val ^ 2 % 7 = 1 ∨ u.val ^ 2 % 7 = 2 ∨ u.val ^ 2 % 7 = 4)
        u (by dsimp [u]; omega)
    have id : (r % 7) ^ 2 % 7 = r ^ 2 % 7 := (Nat.mod_modEq r 7).pow 2
    simpa only [u, id] using z
  refine ⟨a, lt, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  change d.val % (t * 7) = t ∨ d.val % (t * 7) = 2 * t ∨ d.val % (t * 7) = 4 * t
  rw [← v]; rcases sq with z | z | z <;> simp [z, mul_comm]

private abbrev V (k : ℕ) :=
  Res k × Res k × Res k × Res k × Res k

private def base (k : ℕ) : Finset (V k) :=
  univ.filter fun (x, y, z, s, t) =>
    (x.val = 1 ∨ x.val % 7 = 0 ∧ (y.val = 1 ∨ y.val % 7 = 0 ∧ z.val = 1)) ∧
      s.val ^ 2 ≡ x.val * y.val + 5 * z.val ^ 2 [MOD 7 ^ k] ∧
        s.val ^ 2 ≡ 5 * t.val ^ 2 + (x.val + y.val) * (x.val + 2 * y.val) [MOD 7 ^ k]

private def D (k : ℕ) (v : V k) : Res k :=
  let (x, y, z, _, _) := v
  ⟨(12 * x.val ^ 2 + 111 * y.val ^ 2 + 13 * z.val ^ 2) % (7 ^ k),
    Nat.mod_lt _ (pow_pos (by decide) _)⟩

private def red {k : ℕ} (v : V k) : V 1 :=
  let (x, y, z, s, t) := v
  let f (a : Res k) : Res 1 := ⟨a.val % 7, by omega⟩
  (f x, f y, f z, f s, f t)

private abbrev rg (v : V 1) : Prop :=
  let (x, y, z, _, t) := v
  x.val = 1 ∧
    (10 * t.val * 26 * x.val * z.val) % 7 ≠ (10 * t.val * 10 * z.val * 222 * y.val) % 7

private def squareBase : Finset (V 1) :=
  (base 1).filter fun v => D 1 v ∈ layer 1 0

private def branch : Finset (V 1) :=
  (base 1).filter fun v => (D 1 v).val = 0

private def grid : Finset (V 1) :=
  ((univ : Finset (Res 1)).filter fun x => x.val = 0 ∨ x.val = 1).biUnion fun x =>
    (univ : Finset (Res 1)).biUnion fun y =>
      ((univ : Finset (Res 1)).filter fun z =>
            (x.val = 1 ∨ x.val = 0 ∧ (y.val = 1 ∨ y.val = 0 ∧ z.val = 1))).biUnion
        fun z =>
        ((univ : Finset (Res 1)).filter fun s =>
              s.val ^ 2 ≡ x.val * y.val + 5 * z.val ^ 2 [MOD 7]).biUnion
          fun s =>
          ((univ : Finset (Res 1)).filter fun t =>
                s.val ^ 2 ≡ 5 * t.val ^ 2 + (x.val + y.val) * (x.val + 2 * y.val) [MOD
                  7]).image
            fun t => (x, y, z, s, t)

private lemma oneBase : base 1 = grid := by
  ext ⟨x, y, z, s, t⟩
  simp only [grid, base, mem_filter, mem_biUnion, mem_image, mem_univ, true_and,
    Prod.mk.injEq, Nat.mod_eq_of_lt (show x.val < 7 from x.isLt),
    Nat.mod_eq_of_lt (show y.val < 7 from y.isLt)]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨x, by tauto, y, z, a, s, b, t, c, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨_, _, _, _, a, _, b, _, c, rfl, rfl, rfl, rfl, rfl⟩; exact ⟨a, b, c⟩

private lemma residue :
    (base 1).card = 36 ∧
      squareBase.card = 20 ∧
        branch.card = 4 ∧
          ((base 1) \ (squareBase ∪ branch)).card = 12 ∧ ∀ v ∈ branch, rg v := by
  have nums :
    (base 1).card = 36 ∧
      squareBase.card = 20 ∧
        branch.card = 4 ∧ ((base 1) \ (squareBase ∪ branch)).card = 12 :=
    by unfold squareBase branch; rw [oneBase]; decide +kernel
  have ranks : (branch.filter fun v => ¬rg v) = ∅ := by
    unfold branch; rw [oneBase]
    decide +kernel
  exact
    ⟨nums.1, nums.2.1, nums.2.2.1, nums.2.2.2, fun v hv => by
      by_contra n
      have e : v ∈ branch.filter (fun w => ¬rg w) := mem_filter.mpr ⟨hv, n⟩
      rw [ranks] at e; exact notMem_empty v e⟩

private lemma witnesses :
    ((1, 1, 3, 2, 1) : V 1) ∈ squareBase ∧
      ((1, 0, 0, 0, 2) : V 1) ∈ (base 1) \ (squareBase ∪ branch) ∧
        ((1, 2, 1, 0, 2) : V 1) ∈ branch :=
  by unfold squareBase branch; rw [oneBase]; decide +kernel

private lemma fiberSum {A B : Type*} [DecidableEq B] (s : Finset A) (g : A → B)
    (t : Finset B) :
    (s.filter fun x => g x ∈ t).card = ∑ b ∈ t, (s.filter fun x => g x = b).card := by
  simpa using (sum_fiberwise_eq_sum_filter s t g (fun _ : A => (1 : ℕ))).symm

private lemma Dred {k : ℕ} (h : 0 < k) (v : V k) : (D k v).val % 7 = (D 1 (red v)).val := by
  obtain ⟨x, y, z, s, t⟩ := v
  let f (x y z : ℕ) := 12 * x ^ 2 + 111 * y ^ 2 + 13 * z ^ 2
  change f x.val y.val z.val % (7 ^ k) % 7 = f (x.val % 7) (y.val % 7) (z.val % 7) % 7
  rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 7 h.ne')]; dsimp [f]
  exact
    (((Nat.ModEq.refl 12).mul ((Nat.mod_modEq _ _).symm.pow 2)).add
          ((Nat.ModEq.refl 111).mul ((Nat.mod_modEq _ _).symm.pow 2))).add
      ((Nat.ModEq.refl 13).mul ((Nat.mod_modEq _ _).symm.pow 2))

private lemma level0 {k : ℕ} (d : Res k) : d ∈ layer k 0 ↔ unitSq d.val := by
  simp [layer, unitSq]

private lemma layerDiv {k a : ℕ} (p : 0 < a) {d : Res k} (h : d ∈ layer k a) :
    7 ∣ d.val := by
  let t := 7 ^ (2 * a); have dt : 7 ∣ t := dvd_pow_self _ (by omega)
  have dm : 7 ∣ 7 ^ (2 * a + 1) := dvd_pow_self _ (by omega)
  have e := (Nat.mod_modEq d.val (7 ^ (2 * a + 1))).of_dvd dm
  apply Nat.modEq_zero_iff_dvd.mp; apply e.symm.trans; apply Nat.modEq_zero_iff_dvd.mpr
  have z :
    d.val % (7 ^ (2 * a + 1)) = t ∨
      d.val % (7 ^ (2 * a + 1)) = 2 * t ∨ d.val % (7 ^ (2 * a + 1)) = 4 * t :=
    (mem_filter.mp h).2
  rcases z with z | z | z <;> rw [z] <;>
    first
    | exact dt
    | exact dvd_mul_of_dvd_right dt _

private def Smooth (k : ℕ) : Prop :=
  (∀ x ∈ base k, red x ∈ base 1) ∧
    (∀ p ∈ base 1, ((base k).filter fun x => red x = p).card = 7 ^ (2 * k - 2)) ∧
      (∀ p ∈ branch,
        ∀ d : Res k,
          7 ∣ d.val → ((base k).filter fun x => red x = p ∧ D k x = d).card = 7 ^ (k - 1))

private lemma hist {k : ℕ} (hk : 0 < k) (h : Smooth k) :
    (base k).card = 36 * 7 ^ (2 * k - 2) ∧
      ((base k).filter fun x => D k x ∈ layer k 0).card = 20 * 7 ^ (2 * k - 2) ∧
        (∀ a : ℕ,
            0 < a →
              2 * a < k →
                ((base k).filter fun x => D k x ∈ layer k a).card =
                  12 * 7 ^ (2 * k - 2 * a - 2)) ∧
          ((base k).filter fun x => (D k x).val = 0).card = 4 * 7 ^ (k - 1) := by
  have reindex (S : Finset (V 1)) (sub : S ⊆ base 1) :
    ((base k).filter fun x => red x ∈ S).card = S.card * 7 ^ (2 * k - 2) := by
    rw [fiberSum]
    simp only [sum_congr rfl (fun p hp => h.2.1 p (sub hp)), sum_const, smul_eq_mul]
  have tot := reindex (base 1) (fun _ h => h)
  rw [residue.1, filter_true_of_mem h.1] at tot
  have reg := reindex squareBase (filter_subset ..); rw [residue.2.1] at reg
  have regEq :
    ((base k).filter fun x => red x ∈ squareBase) =
      ((base k).filter fun x => D k x ∈ layer k 0) := by
    apply filter_congr; intro x hx
    rw [squareBase, mem_filter, and_iff_right (h.1 x hx), level0, level0]; unfold unitSq
    rw [Nat.mod_eq_of_lt (show (D 1 (red x)).val < 7 from (D 1 (red x)).isLt), Dred hk]
  rw [regEq] at reg
  have valCount (d : Res k) (hd : 7 ∣ d.val) :
    ((base k).filter fun x => D k x = d).card = 4 * 7 ^ (k - 1) := by
    let s := (base k).filter fun x => D k x = d
    have z : s.filter (fun x => red x ∈ branch) = s :=
      filter_true_of_mem
        (fun x hx => by
          obtain ⟨a, b⟩ := mem_filter.mp hx; apply mem_filter.mpr
          refine ⟨h.1 x a, ?_⟩; rw [← Dred hk x, b, Nat.mod_eq_zero_of_dvd hd])
    have e := fiberSum s red branch; rw [z] at e; rw [e]
    have term (p : V 1) (hp : p ∈ branch) :
      (s.filter fun x => red x = p).card = 7 ^ (k - 1) := by
      simpa only [s, filter_filter, and_comm] using h.2.2 p hp d hd
    rw [sum_congr rfl term]; simp only [sum_const, smul_eq_mul, residue.2.2.1]
  refine ⟨tot, reg, ?_, ?_⟩
  · intro a pos small; rw [fiberSum]
    rw [sum_congr rfl (fun d hd => valCount d (layerDiv pos hd))]
    simp only [sum_const, smul_eq_mul, layCard k a small]
    rw [show 2 * k - 2 * a - 2 = (k - (2 * a + 1)) + (k - 1) by omega, pow_add]; ring
  · let z : Res k := ⟨0, pow_pos (by decide) _⟩; have e := valCount z (dvd_zero 7)
    convert e using 2; ext x; simp only [mem_filter, and_congr_right_iff]; intro _
    exact ⟨fun v => Fin.ext v, fun v => congrArg Fin.val v⟩

private lemma only {k : ℕ} (d : Res k) (nz : d.val ≠ 0)
    (out : ∀ a : ℕ, 2 * a < k → d ∉ layer k a) : (roots k d.val).card = 0 := by
  by_contra! n
  obtain ⟨a, p, m⟩ := rootClass d nz (Finset.card_pos.mp (Nat.pos_of_ne_zero n))
  exact out a p m

private lemma fiber2 (d : Res 2) :
    (roots 2 d.val).card = if d.val = 0 then 7 else if d ∈ layer 2 0 then 2 else 0 := by
  split_ifs with z s
  · rw [z, zeroSize]; rfl
  · exact layerRoots (a := 0) (k := 2) (by decide) d s
  · exact
      only d z
        (fun a ha => by
          obtain rfl : a = 0 := by omega
          exact s)

private lemma tally {A : Type*} (s : Finset A) (f : A → ℕ) (tot : s.card = 1764)
    (e2 : (s.filter fun x => f x = 2).card = 980)
    (e7 : (s.filter fun x => f x = 7).card = 28)
    (img : ∀ x : A, f x = 0 ∨ f x = 2 ∨ f x = 7) :
    (s.filter fun x => f x = 0).card = 756 ∧
      (s.filter fun x => f x = 2).card = 980 ∧
        (s.filter fun x => f x = 7).card = 28 ∧ ∑ x ∈ s, f x = 2156 := by
  let I : Finset ℕ := {0, 2, 7}
  have cover (x : A) (_ : x ∈ s) : f x ∈ I := by simpa [I] using img x
  have cnt := fiberSum s f I; rw [filter_true_of_mem cover, tot] at cnt
  norm_num [I, e2, e7] at cnt
  refine ⟨by omega, e2, e7, ?_⟩
  have sum := sum_fiberwise_eq_sum_filter s I f f; rw [filter_true_of_mem cover] at sum
  rw [← sum]
  have w (i : ℕ) :
    (∑ x ∈ s.filter (fun x => f x = i), f x) = (s.filter fun x => f x = i).card * i := by
    rw [sum_congr rfl (fun _ hx => (mem_filter.mp hx).2), sum_const, smul_eq_mul]
  norm_num [w, I, e2, e7]

private lemma histSpecial {A : Type*} (s : Finset A) (g : A → Res 2) (tot : s.card = 1764)
    (reg : (s.filter fun x => g x ∈ layer 2 0).card = 980)
    (zero : (s.filter fun x => (g x).val = 0).card = 28) :
    let f (x : A) := (roots 2 (g x).val).card
    (s.filter fun x => f x = 0).card = 756 ∧
      (s.filter fun x => f x = 2).card = 980 ∧
        (s.filter fun x => f x = 7).card = 28 ∧ ∑ x ∈ s, f x = 2156 := by
  intro f; apply tally s f tot
  · refine Eq.trans (congrArg Finset.card (Finset.filter_congr ?_)) reg; intro x _
    change (roots 2 (g x).val).card = 2 ↔ _; rw [fiber2]; by_cases z : (g x).val = 0
    · have n : g x ∉ layer 2 0 := by rw [level0]; simp [unitSq, z]
      simp [z, n]
    · by_cases m : g x ∈ layer 2 0 <;> simp [z, m]
  · refine Eq.trans (congrArg Finset.card (Finset.filter_congr ?_)) zero; intro x _
    change (roots 2 (g x).val).card = 7 ↔ _; rw [fiber2]; by_cases z : (g x).val = 0
    · simp [z]
    · by_cases m : g x ∈ layer 2 0 <;> simp [z, m]
  · intro x; dsimp only [f]; rw [fiber2]; split_ifs <;> simp

private lemma mod49 (h : Smooth 2) :
    let s := base 2
    let f (x : V 2) := (roots 2 (D 2 x).val).card
    (s.filter fun x => f x = 0).card = 756 ∧
      (s.filter fun x => f x = 2).card = 980 ∧
        (s.filter fun x => f x = 7).card = 28 ∧ ∑ x ∈ s, f x = 2156 := by
  obtain ⟨a, b, _, c⟩ := hist (k := 2) (by decide) h
  exact histSpecial (base 2) (D 2) a b c

private lemma upstairs7 : ∑ x ∈ base 1, (roots 1 (D 1 x).val).card = 44 := by
  rw [oneBase]; decide +kernel

/-- **Seven-adic fibers of a double cover of two quadrics.**
Normalize the first unit among $x,y,z$ to one in the projective equations
$s^2=xy+5z^2$, $s^2-5t^2=(x+y)(x+2y)$. Add $u^2=D=12x^2+111y^2+13z^2$.
Modulo seven, $20$ base points have nonzero square $D$, $12$ have nonsquare
$D$, and four have $D=0$. Representatives are $(1,1,3,2,1)$, $(1,0,0,0,2)$,
and $(1,2,1,0,2)$, respectively. There are $44$ points upstairs. At each
branch point $x=1$, and the determinant of the derivatives of the three
forms in $y,t,z$ is $(-10t)(-26xz+2220yz)$, a unit modulo seven.

For $k\ge1$, use smooth reduction: each base residue has $7^{2k-2}$
normalized lifts modulo $7^k$. At a branch point use $D$ as one of two
smooth coordinates: for each fixed $D$ divisible by seven there are
$7^{k-1}$ lifts of that point. Then $20\cdot7^{2k-2}$ base points have
two points upstairs. For each $a\ge1$ with $2a<k$, exactly
$12\cdot7^{2k-2a-2}$ base points have $2\cdot7^a$ points upstairs:
$D$ is $7^{2a}$ times a unit congruent to $1,2$ or $4$ modulo seven.
There are $4\cdot7^{k-1}$ base points with $D=0$ modulo $7^k$; each has
$7^{\lfloor k/2\rfloor}$ points upstairs. All other fibers are empty.
At $49$ there are $756$ empty fibers, $980$ of size two and $28$ of size
seven, for $2156$ points upstairs. These are local counts only.

Source: B. Viray, [Rational points on surfaces](https://sites.math.washington.edu/~bviray/AWS/AWSLectureNotes_Viray.pdf#page=16),
Example 3.5 and Theorem 5.1, pp. 9 and 15–17. The surface and its double
cover come from the notes. The fiber counts at seven are derived here. -/
public theorem seven_adic_fiber_sizes_of_the_three_quadric_double_cover :
    let R (k : ℕ) := Fin (7 ^ k)
    let V (k : ℕ) := R k × R k × R k × R k × R k
    let B (k : ℕ) : Finset (V k) :=
      univ.filter fun (x, y, z, s, t) =>
        (x.val = 1 ∨ x.val % 7 = 0 ∧ (y.val = 1 ∨ y.val % 7 = 0 ∧ z.val = 1)) ∧
          s.val ^ 2 ≡ x.val * y.val + 5 * z.val ^ 2 [MOD 7 ^ k] ∧
            s.val ^ 2 ≡ 5 * t.val ^ 2 + (x.val + y.val) * (x.val + 2 * y.val) [MOD 7 ^ k]
    let D (k : ℕ) (v : V k) : R k :=
      let (x, y, z, _, _) := v
      ⟨(12 * x.val ^ 2 + 111 * y.val ^ 2 + 13 * z.val ^ 2) % (7 ^ k),
        Nat.mod_lt _ (pow_pos (by decide) _)⟩
    let L (k a : ℕ) : Finset (R k) :=
      univ.filter fun d =>
        d.val % (7 ^ (2 * a + 1)) = 7 ^ (2 * a) ∨
          d.val % (7 ^ (2 * a + 1)) = 2 * 7 ^ (2 * a) ∨
            d.val % (7 ^ (2 * a + 1)) = 4 * 7 ^ (2 * a)
    let N (k : ℕ) (d : R k) :=
      ((univ : Finset (R k)).filter fun u => u.val ^ 2 ≡ d.val [MOD 7 ^ k]).card
    let S := (B 1).filter fun v => D 1 v ∈ L 1 0
    let Z := (B 1).filter fun v => (D 1 v).val = 0
    let red (k : ℕ) (v : V k) : V 1 :=
      let (x, y, z, s, t) := v
      let f (a : R k) : R 1 := ⟨a.val % 7, by omega⟩
      (f x, f y, f z, f s, f t)
    let lift (k : ℕ) :=
      (∀ x ∈ B k, red k x ∈ B 1) ∧
        (∀ p ∈ B 1, ((B k).filter fun x => red k x = p).card = 7 ^ (2 * k - 2)) ∧
          (∀ p ∈ Z,
            ∀ d : R k,
              7 ∣ d.val →
                ((B k).filter fun x => red k x = p ∧ D k x = d).card = 7 ^ (k - 1))
    ((B 1).card = 36 ∧
        S.card = 20 ∧
          Z.card = 4 ∧
            ((B 1) \ (S ∪ Z)).card = 12 ∧
              ∀ v ∈ Z,
                let (x, y, z, _, t) := v
                x.val = 1 ∧
                  (10 * t.val * 26 * x.val * z.val) % 7 ≠
                    (10 * t.val * 10 * z.val * 222 * y.val) % 7) ∧
      (((1, 1, 3, 2, 1) : V 1) ∈ S ∧
          ((1, 0, 0, 0, 2) : V 1) ∈ (B 1) \ (S ∪ Z) ∧ ((1, 2, 1, 0, 2) : V 1) ∈ Z) ∧
        (∑ x ∈ B 1, N 1 (D 1 x)) = 44 ∧
          (∀ (k : ℕ) (d : R k),
              (d.val = 0 → N k d = 7 ^ (k / 2)) ∧
                (∀ a : ℕ, 2 * a < k → d ∈ L k a → N k d = 2 * 7 ^ a) ∧
                  (d.val ≠ 0 → (∀ a : ℕ, 2 * a < k → d ∉ L k a) → N k d = 0)) ∧
            (∀ k : ℕ,
                0 < k →
                  lift k →
                    (B k).card = 36 * 7 ^ (2 * k - 2) ∧
                      ((B k).filter fun x => D k x ∈ L k 0).card = 20 * 7 ^ (2 * k - 2) ∧
                        (∀ a : ℕ,
                            0 < a →
                              2 * a < k →
                                ((B k).filter fun x => D k x ∈ L k a).card =
                                  12 * 7 ^ (2 * k - 2 * a - 2)) ∧
                          ((B k).filter fun x => (D k x).val = 0).card =
                            4 * 7 ^ (k - 1)) ∧
              (lift 2 →
                let f (x : V 2) := N 2 (D 2 x)
                ((B 2).filter fun x => f x = 0).card = 756 ∧
                  ((B 2).filter fun x => f x = 2).card = 980 ∧
                    ((B 2).filter fun x => f x = 7).card = 28 ∧ ∑ x ∈ B 2, f x = 2156) := by
  intro R V B D L N S Z red lift
  refine ⟨residue, witnesses, upstairs7, ?_, fun _ hk h => hist hk h, mod49⟩
  intro k d; refine ⟨?_, fun a p h => layerRoots p d h, only d⟩; intro z
  change (roots k d.val).card = _; rw [z, zeroSize]


end DoubleCoverSeven
