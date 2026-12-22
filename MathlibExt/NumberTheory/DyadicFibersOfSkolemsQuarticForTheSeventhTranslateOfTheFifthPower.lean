/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Int.ModEq
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Dyadic fibers of Skolem’s quartic for the equation y² = x⁵ + 7 -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def quart (x y u v : ℤ) : ℤ :=
  (u - x ^ 2) ^ 2 + (v - u ^ 2) ^ 2 + (y ^ 2 - x * v - 7) ^ 2

private def cur (n : ℕ) (p : Fin n × Fin n) : Prop :=
  (p.2.val ^ 2) % n = (p.1.val ^ 5 + 7) % n

private def xs (n : ℕ) : Finset (Fin n) :=
  univ.filter (fun x ↦ ∃ y : Fin n, (y.val ^ 2) % n = (x.val ^ 5 + 7) % n)

private def pair (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter (fun p ↦ (p.2.val ^ 2) % n = (p.1.val ^ 5 + 7) % n)

private def countC : Fin 8 → ℕ :=
  ![2, 2, 4, 8, 16, 32, 64, 128]

private def countX : Fin 8 → ℕ :=
  ![2, 1, 2, 2, 3, 4, 7, 12]

private theorem sumSq (r : ℕ) (a b c : ℤ) :
    (4 : ℤ) ^ r ∣ a ^ 2 + b ^ 2 + c ^ 2 ↔
      (2 : ℤ) ^ r ∣ a ∧ (2 : ℤ) ^ r ∣ b ∧ (2 : ℤ) ^ r ∣ c := by
  induction r generalizing a b c with
  | zero => simp
  | succ r ih =>
    constructor
    · intro h;
      have h4 : (4 : ℤ) ∣ a ^ 2 + b ^ 2 + c ^ 2 :=
        dvd_trans (by rw [pow_succ]; exact dvd_mul_left _ _) h
      have m (t : ℤ) : t ^ 2 % 4 = t % 2 := by
        have e : t ^ 2 % 4 = (t % 4) ^ 2 % 4 :=
          (show t ≡ t % 4 [ZMOD 4] by exact (Int.mod_modEq t 4).symm).pow 2
        rw [e]; have bnd : t % 4 < 4 := Int.emod_lt_of_pos _ (by decide);
        have pos : 0 ≤ t % 4 := Int.emod_nonneg _ (by
        decide)
        interval_cases h : t % 4 <;> norm_num <;> omega
      have z := Int.emod_eq_zero_of_dvd h4;
      rw [Int.add_emod, Int.add_emod (a ^ 2), m a, m b, m c] at z
      have aa : a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 := by omega
      obtain ⟨a, rfl⟩ := Int.dvd_of_emod_eq_zero aa.1;
      obtain ⟨b, rfl⟩ := Int.dvd_of_emod_eq_zero aa.2.1;
      obtain ⟨c, rfl⟩ := Int.dvd_of_emod_eq_zero aa.2.2
      have h' : (4 : ℤ) ^ r ∣ a ^ 2 + b ^ 2 + c ^ 2 := by
        obtain ⟨j, hj⟩ := h; refine ⟨j, ?_⟩
        rw [pow_succ] at hj;
        linarith only [show 4 * (a ^ 2 + b ^ 2 + c ^ 2) = 4 * (4 ^ r * j) by
            linear_combination hj]
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩ := (ih _ _ _).mp h'; rw [hu, hv, hw, pow_succ];
      exact ⟨⟨u, by ring⟩, ⟨v, by ring⟩, ⟨w, by ring⟩⟩
    · rintro ⟨⟨u, rfl⟩, ⟨v, rfl⟩, ⟨w, rfl⟩⟩; refine ⟨u ^ 2 + v ^ 2 + w ^ 2, ?_⟩;
      rw [show (4 : ℤ) ^ (r + 1) = ((2 : ℤ) ^ (r + 1)) ^ 2 by
          rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num];
      ring

private theorem reduce (r : ℕ) (x y u v : ℤ) :
    (4 : ℤ) ^ r ∣ quart x y u v ↔
      u ≡ x ^ 2 [ZMOD (2 : ℤ) ^ r] ∧
        v ≡ u ^ 2 [ZMOD (2 : ℤ) ^ r] ∧ y ^ 2 ≡ x * v + 7 [ZMOD (2 : ℤ) ^ r] := by
  rw [quart, sumSq]
  rw [Int.modEq_comm (a := u), Int.modEq_comm (a := v), Int.modEq_comm (a := y ^ 2)];
  simp only [Int.modEq_iff_dvd]; ring_nf

private abbrev Q4 (n : ℕ) :=
  (Fin n × Fin n) × (Fin n × Fin n)

private def join {n : ℕ} (x y : Fin n) : Fin (n * n) :=
  finProdFinEquiv (x, y)

private def low {n : ℕ} (z : Fin (n * n)) : Fin n :=
  (finProdFinEquiv.symm z).2

private def high {n : ℕ} (z : Fin (n * n)) : Fin n :=
  (finProdFinEquiv.symm z).1

private def lifts {n : ℕ} [_inst : NeZero n] (p : Fin n × Fin n) (h : Q4 n) : Q4 (n * n) :=
  ((join h.1.1 p.1, join h.1.2 p.2), (join h.2.1 (p.1 ^ 2), join h.2.2 (p.1 ^ 4)))

private def loPoint {n : ℕ} (z : Q4 (n * n)) :=
  (low z.1.1, low z.1.2)

private def hiPoint {n : ℕ} (z : Q4 (n * n)) : Q4 n :=
  ((high z.1.1, high z.1.2), (high z.2.1, high z.2.2))

private theorem modLow {n : ℕ} [NeZero n] (v : Fin (n * n)) :
    (v.val : ℤ) ≡ ((low v).val : ℤ) [ZMOD (n : ℤ)] := by
  have hh := finProdFinEquiv.apply_symm_apply v; have q := congrArg Fin.val hh;
  rw [finProdFinEquiv_apply_val] at q; change (low v).val + n * (high v).val = v.val at q;
  rw [← q]; push_cast; exact Int.add_mul_emod_self_left _ _ _

private theorem modFin {n : ℕ} [NeZero n] (a b : Fin n) :
    (a.val : ℤ) ≡ (b.val : ℤ) [ZMOD (n : ℤ)] ↔ a = b := by
  rw [Int.natCast_modEq_iff]
  change a.val % n = b.val % n ↔ a = b;
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt, Fin.val_eq_val]

private theorem iffMod {n a b c d : ℤ} (h : a ≡ b [ZMOD n]) (g : c ≡ d [ZMOD n]) :
    (a ≡ c [ZMOD n]) ↔ b ≡ d [ZMOD n] :=
  ⟨fun e ↦ h.symm.trans (e.trans g), fun e ↦ h.trans (e.trans g.symm)⟩

private theorem lowJoin {n : ℕ} (a b : Fin n) : low (join a b) = b :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (a, b))

private theorem criterion (r : ℕ) (z : Q4 ((2 ^ r) * (2 ^ r))) :
    (4 : ℤ) ^ r ∣ quart z.1.1.val z.1.2.val z.2.1.val z.2.2.val ↔
      cur (2 ^ r) (loPoint z) ∧ z = lifts (loPoint z) (hiPoint z) := by
  let n := 2 ^ r; let x := low z.1.1; let y := low z.1.2; let u := low z.2.1;
  let v := low z.2.2
  have l (t : Fin (n * n)) := modLow t
  have powL (a : Fin n) (k : ℕ) : ((a ^ k).val : ℤ) ≡ (a.val : ℤ) ^ k [ZMOD (n : ℤ)] := by
    rw [← Int.natCast_pow, Int.natCast_modEq_iff]; change _ % n = _ % n;
    rw [Fin.val_pow, Nat.mod_mod]
  have he : z = lifts (loPoint z) (hiPoint z) ↔ u = x ^ 2 ∧ v = x ^ 4 := by
    have ej (t : Fin (n * n)) : join (high t) (low t) = t :=
      finProdFinEquiv.apply_symm_apply t
    constructor
    · intro a; constructor
      · simpa only [lifts, loPoint, lowJoin] using congrArg (fun t ↦ low t.2.1) a
      · simpa only [lifts, loPoint, lowJoin] using congrArg (fun t ↦ low t.2.2) a
    · rintro ⟨h1, h2⟩; unfold lifts loPoint hiPoint;
      change _ = ((join _ x, join _ y), (join _ (x ^ 2), join _ (x ^ 4))); rw [← h1, ← h2];
      simp only [x, y, u, v, ej]
  rw [he, reduce]; change _ ∧ _ ∧ _ ↔ cur n (x, y) ∧ _
  have ex : ((z.1.1.val : ℤ) ^ 2) ≡ ((x ^ 2).val : ℤ) [ZMOD (n : ℤ)] :=
    ((l z.1.1).pow 2).trans (powL x 2).symm
  have eu : ((z.2.1.val : ℤ) ^ 2) ≡ ((u ^ 2).val : ℤ) [ZMOD (n : ℤ)] :=
    ((l z.2.1).pow 2).trans (powL u 2).symm
  have g1 : (z.2.1.val : ℤ) ≡ (z.1.1.val : ℤ) ^ 2 [ZMOD (n : ℤ)] ↔ u = x ^ 2 :=
    (iffMod (l z.2.1) ex).trans (modFin _ _)
  have g2 : (z.2.2.val : ℤ) ≡ (z.2.1.val : ℤ) ^ 2 [ZMOD (n : ℤ)] ↔ v = u ^ 2 :=
    (iffMod (l z.2.2) eu).trans (modFin _ _)
  have natcur : cur n (x, y) ↔ (y.val : ℤ) ^ 2 ≡ (x.val : ℤ) ^ 5 + 7 [ZMOD (n : ℤ)] := by
    unfold cur; norm_cast
  have g3 (hv : v = x ^ 4) :
    (z.1.2.val : ℤ) ^ 2 ≡ (z.1.1.val : ℤ) * (z.2.2.val : ℤ) + 7 [ZMOD (n : ℤ)] ↔
      cur n (x, y) := by
    rw [natcur]; apply iffMod ((l z.1.2).pow 2)
    have v4 : (z.2.2.val : ℤ) ≡ (x.val : ℤ) ^ 4 [ZMOD (n : ℤ)] :=
      (l z.2.2).trans (by
    change (v.val : ℤ) ≡ _ [ZMOD (n : ℤ)]; rw [hv]; exact powL x 4)
    convert ((l z.1.1).mul v4).add (Int.ModEq.refl 7) using 1; ring
  change (_ ≡ _ [ZMOD (n : ℤ)]) ∧ (_ ≡ _ [ZMOD (n : ℤ)]) ∧ (_ ≡ _ [ZMOD (n : ℤ)]) ↔ _;
  rw [g1, g2]; constructor
  · rintro ⟨h1, h2, h3⟩; have h4 : v = x ^ 4 := by rw [h2, h1, ← pow_mul]
    exact ⟨(g3 h4).mp h3, h1, h4⟩
  · rintro ⟨h, h1, h4⟩; exact ⟨h1, by rw [h1, h4, ← pow_mul], (g3 h4).mpr h⟩

private def eqLift (r : ℕ) :
    { z : Q4 ((2 ^ r) * (2 ^ r)) //
        (4 : ℤ) ^ r ∣ quart z.1.1.val z.1.2.val z.2.1.val z.2.2.val } ≃
      { p : Fin (2 ^ r) × Fin (2 ^ r) // cur (2 ^ r) p } × Q4 (2 ^ r)
    where
  toFun z := (⟨loPoint z.val, ((criterion _ _).mp z.property).1⟩, hiPoint z.val)
  invFun
    q :=
    ⟨lifts q.1.val q.2, by
      rw [criterion]
      simpa [lifts, loPoint, hiPoint, high, low, join] using q.1.property⟩
  left_inv z := Subtype.ext ((criterion _ _ |>.mp z.property).2.symm)
  right_inv
    q := by
    rcases q with ⟨⟨⟨x, y⟩, h⟩, ⟨a, b⟩, ⟨c, d⟩⟩
    simp [lifts, loPoint, hiPoint, high, low, join]

private def smallY (n : ℕ) :=
  univ.filter (fun y : Fin n ↦ n = 2 ∨ y.val % 2 = 0)

private def targ {n : ℕ} (y : Fin n) : ℕ :=
  (y.val ^ 2 + 7 * n - 7) % n

private def recoverX {n : ℕ} [NeZero n] (y : Fin n) : Fin n :=
  Fin.ofNat n ((targ y) ^ 77)

private theorem graphC (i : Fin 8) :
    let n := 2 ^ (i.val + 1);
    ∀ x y : Fin n, cur n (x, y) ↔ y ∈ smallY n ∧ x = recoverX y := by
  intro n; have n0 : 0 < n := by positivity
  have h1 : ∀ x : Fin n, x.val % 2 = 1 ∨ n = 2 → ((x.val ^ 5 % n) ^ 77) % n = x.val := by
    fin_cases i <;> decide +kernel
  have h2 : ∀ x : Fin n, ¬(x.val % 2 = 1 ∨ n = 2) → (x.val ^ 5 % n) % 4 = 0 := by
    fin_cases i <;> decide +kernel
  have h3 :
    ∀ y : Fin n,
      (y ∈ smallY n → ((recoverX y).val ^ 5 + 7) % n = y.val ^ 2 % n) ∧
        (y ∉ smallY n → (targ y) % 4 = 2) ∧ (y ∈ smallY n → (targ y) % 2 = 1 ∨ n = 2) :=
    by fin_cases i <;> decide +kernel
  have h4 : ∀ x : Fin n, x.val % 2 = 1 → (x.val ^ 5 % n) % 2 = 1 := by
    fin_cases i <;> decide +kernel
  intro x y; constructor
  · intro h;
    have modx : x.val ^ 5 % n = targ y := by
      have q : ((x.val ^ 5 + 7) % n + 7 * n - 7) % n = x.val ^ 5 % n := by
        have h7 : 7 ≤ 7 * n := by omega
        rw [Nat.add_sub_assoc h7, Nat.mod_add_mod,
          show x.val ^ 5 + 7 + (7 * n - 7) = x.val ^ 5 + 7 * n by omega,
          Nat.add_mul_mod_self_right]
      rw [← q, ← h]; unfold targ; have hh : 7 ≤ 7 * n := by omega
      rw [Nat.add_sub_assoc hh, Nat.mod_add_mod, Nat.add_sub_assoc hh]
    have ok : y ∈ smallY n := by
      by_contra hn; have b := (h3 y).2.1 hn; rw [← modx] at b; by_cases o : x.val % 2 = 1
      · have bb := h4 x o; omega
      · have nn : n ≠ 2 := by intro e; apply hn; exact mem_filter.mpr ⟨mem_univ _, Or.inl e⟩
        have bb := h2 x (not_or.mpr ⟨o, nn⟩); omega
    have xo : x.val % 2 = 1 ∨ n = 2 := by
      by_contra hn; have bb := h2 x hn
      have b := (h3 y).2.2 ok; rw [← modx] at b; omega
    exact ⟨ok, Fin.ext (by change x.val = (targ y) ^ 77 % n; rw [← modx, h1 x xo])⟩
  · rintro ⟨h, rfl⟩; exact ((h3 y).1 h).symm

private theorem counts (i : Fin 8) :
    let n := 2 ^ (i.val + 1);
    (pair n).card = countC i ∧ (xs n).card = countX i := by
  intro n
  have hp : pair n = (smallY n).image (fun y ↦ (recoverX y, y)) := by
    ext p; rcases p with ⟨a, b⟩; simp only [pair, mem_filter, mem_univ, true_and, mem_image];
    change cur n (a, b) ↔ _; rw [graphC i]; constructor
    · rintro ⟨h, rfl⟩; exact ⟨b, h, rfl⟩
    · rintro ⟨t, h, eq⟩; cases eq; exact ⟨h, rfl⟩
  have hx : xs n = (smallY n).image recoverX := by
    ext a; simp only [xs, mem_filter, mem_univ, true_and, mem_image]; constructor
    · rintro ⟨y, h⟩; obtain ⟨hy, eq⟩ := (graphC i _ _).mp h; exact ⟨y, hy, eq.symm⟩
    · rintro ⟨y, h, rfl⟩; exact ⟨y, (graphC i _ _).mpr ⟨h, rfl⟩⟩
  rw [hp, hx, card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h)];
  fin_cases i <;> decide +kernel

/-- **Dyadic fibers of Skolem’s quartic for the equation y² = x⁵ + 7**

Put $Q=(u-x^2)^2+(v-u^2)^2+(y^2-xv-7)^2$. For $1\le r\le8$, its zero locus modulo
$2^{2r}$ reduces modulo $2^r$ onto $u=x^2$, $v=u^2$, $y^2=x^5+7$. Each solution of
this system lifts in $2^{4r}$ ways. The counts of solutions of the system are
$2,2,4,8,16,32,64,128$; the counts of possible $x$ are $2,1,2,2,3,4,7,12$.
In particular the quartic has $549755813888$ solutions modulo $65536$.

Source: Bjorn Poonen, [Undecidability in number theory](https://math.mit.edu/~poonen/papers/h10_notices.pdf#page=3),
author's version, p. 3, the worked Skolem substitution for $y^2=x^5+7$. The fibers at
powers of two and their sizes are derived here. -/
public theorem dyadic_fibers_of_skolems_quartic_for_the_seventh_translate_of_the_fifth_power :
    let quart (x y u v : ℤ) : ℤ := (u - x ^ 2) ^ 2 + (v - u ^ 2) ^ 2 + (y ^ 2 - x * v - 7) ^ 2
    let xs (n : ℕ) : Finset (Fin n) :=
      univ.filter (fun x ↦ ∃ y : Fin n, (y.val ^ 2) % n = (x.val ^ 5 + 7) % n)
    let pair (n : ℕ) : Finset (Fin n × Fin n) :=
      univ.filter (fun p ↦ (p.2.val ^ 2) % n = (p.1.val ^ 5 + 7) % n)
    let countC : Fin 8 → ℕ := ![2, 2, 4, 8, 16, 32, 64, 128]
    let countX : Fin 8 → ℕ := ![2, 1, 2, 2, 3, 4, 7, 12]
    ∀ i : Fin 8,
      let r := i.val + 1;
      let n : ℕ := 2 ^ r;
      (∀ x y u v : ℤ,
          (4 : ℤ) ^ r ∣ quart x y u v ↔
            u ≡ x ^ 2 [ZMOD (n : ℤ)] ∧
              v ≡ u ^ 2 [ZMOD (n : ℤ)] ∧ y ^ 2 ≡ x * v + 7 [ZMOD (n : ℤ)]) ∧
        (pair n).card = countC i ∧
          (xs n).card = countX i ∧
            Nat.card
                { z : (Fin (n * n) × Fin (n * n)) × (Fin (n * n) × Fin (n * n)) //
                  (4 : ℤ) ^ r ∣ quart z.1.1.val z.1.2.val z.2.1.val z.2.2.val } =
              countC i * n ^ 4 := by
  intro quart xs pair countC countX i r n;
  refine ⟨reduce r, (counts i).1, (counts i).2, ?_⟩
  change
    Nat.card
        { z : Q4 (n * n) //
          (4 : ℤ) ^ r ∣ MetaMathlibExt.quart z.1.1.val z.1.2.val z.2.1.val z.2.2.val } =
      _;
  rw [Nat.card_congr (eqLift r), Nat.card_prod];
  have h :
    Nat.card { p : Fin n × Fin n // MetaMathlibExt.cur n p } = (MetaMathlibExt.pair n).card := by
    change Nat.card { q : Fin n × Fin n // q.2.val ^ 2 % n = (q.1.val ^ 5 + 7) % n } = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  rw [h, (counts i).1]; unfold Q4; rw [Nat.card_prod, Nat.card_prod, Nat.card_fin];
  dsimp only [n, countC, MetaMathlibExt.countC]; ring

end MetaMathlibExt
