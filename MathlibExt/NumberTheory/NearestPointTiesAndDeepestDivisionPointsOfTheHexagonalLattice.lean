/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Nearest lattice points on the hexagonal division grid -/
namespace MetaMathlibExt
namespace HexGrid
private abbrev V :=
  ℤ × ℤ

private def q (x y : ℤ) :=
  x ^ 2 + x * y + y ^ 2

private def d (n a b : ℤ) (z : V) :=
  q (a - n * z.1) (b - n * z.2)

private def nearest (n a b : ℤ) : Set V :=
  {z | ∀ w : V, d n a b z ≤ d n a b w}

private def code (i : Fin 3) : V :=
  ![((0, 0) : V), (1, 0), (0, 1)] i

private def bary (n a b : ℤ) (i : Fin 3) : ℤ :=
  ![n - a - b, a, b] i

private lemma tri {n a b : ℤ} (N : 0 < n) (A : 0 ≤ a) (B : 0 ≤ b) (C : a + b ≤ n) :
    nearest n a b = {z | ∃ i : Fin 3, z = code i ∧ ∀ j, bary n a b j ≤ bary n a b i} := by
  let u := n - a - b; let h := max u (max a b);
  have J : ∀ i : Fin 3, bary n a b i ≤ h := by
    intro i;
    fin_cases i <;> dsimp [bary, h, u] <;> omega
  have H : ∃ i : Fin 3, bary n a b i = h := by
    rcases le_total a b with K | K <;> rcases le_total u (max a b) with S | S <;>
      first
      | exact ⟨0, by dsimp [h, bary, u] at *; omega⟩
      | exact ⟨1, by dsimp [h, bary, u] at *; omega⟩
      | exact ⟨2, by dsimp [h, bary, u] at *; omega⟩
  have corner (i : Fin 3) : d n a b (code i) = q a b + n * (u - bary n a b i) := by
    fin_cases i <;> dsimp [d, q, code, u, bary] <;> ring
  have gap (z : V) (Z : ∀ i : Fin 3, z ≠ code i) : q a b + n * (u - h) < d n a b z := by
    let i := z.1; let j := z.2
    have neq0 : (i, j) ≠ (0, 0) := Z 0; have neq1 : (i, j) ≠ (1, 0) := Z 1;
    have neq2 : (i, j) ≠ (0, 1) :=
      Z
        2
          -- For each of the three triangle vertices the difference from the distance to any other
            -- lattice point is positive or zero. Equal averaging needs a strictly positive witness.
    let e0 := q i j; let e1 := q (i - 1) j; let e2 := q i (j - 1)
    have qi (x y : ℤ) (nz : (x, y) ≠ (0, 0)) : 1 ≤ q x y := by
      by_contra! H; dsimp [q] at H
      have Y : y = 0 := by
        by_contra N;
        have Q : 1 ≤ y ^ 2 := by
          rcases lt_or_gt_of_ne N with G | G <;>
            nlinarith [sq_nonneg (y + 1), sq_nonneg (y - 1)]
        nlinarith only [sq_nonneg (2 * x + y), H, Q]
      subst y; apply nz; have X : x = 0 := by nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]
      simp [X]
    have p0 : 1 ≤ e0 := qi _ _ neq0;
    have p1 : 1 ≤ e1 :=
      qi _ _
        (by
          intro E; apply neq1;
          apply Prod.ext <;> have A := congrArg Prod.fst E <;>
                have B := congrArg Prod.snd E <;>
              dsimp at * <;>
            omega);
    have p2 : 1 ≤ e2 :=
      qi _ _
        (by
          intro E; apply neq2;
          apply Prod.ext <;> have A := congrArg Prod.fst E <;>
                have B := congrArg Prod.snd E <;>
              dsimp at * <;>
            omega)
    have E :
      d n a b z - (q a b + n * (u - h)) =
        n * (u * (e0 - 1) + a * (e1 - 1) + b * (e2 - 1) + h) :=
      by dsimp [d, q, u, e0, e1, e2, i, j]; ring
    have hpos : 0 < h := by dsimp [h, u]; omega
    have p : 0 < u * (e0 - 1) + a * (e1 - 1) + b * (e2 - 1) + h := by
      dsimp only [u];
      nlinarith [mul_nonneg (sub_nonneg.mpr C) (sub_nonneg.mpr p0),
        mul_nonneg A (sub_nonneg.mpr p1), mul_nonneg B (sub_nonneg.mpr p2)]
    linarith [mul_pos N p]
  ext z; constructor
  · intro Z; obtain ⟨k, K⟩ := H; have W := Z (code k); rw [corner, K] at W; by_contra bad;
    have nz : ∀ i, z ≠ code i := by
      intro i E; apply bad ⟨i, E, ?_⟩; rw [E, corner] at W;
      intro j; apply (J j).trans; by_contra! T; nlinarith [mul_pos N (sub_pos.mpr T)]
    exact (gap z nz).not_ge W
  · rintro ⟨i, rfl, M⟩; intro z; rw [corner]; by_cases Z : ∃ k, z = code k
    · obtain ⟨k, rfl⟩ := Z; rw [corner]; nlinarith [mul_nonneg N.le (sub_nonneg.mpr (M k))]
    · have I := M H.choose; rw [H.choose_spec] at I; have K := le_antisymm (J i) I; rw [K];
      apply (gap z ?_).le; simpa using Z

private lemma flip (n a b : ℤ) (z : V) : d n (n - a) (n - b) (1 - z.1, 1 - z.2) = d n a b z :=
  by dsimp [d, q]; ring

private lemma flipcard (n a b : ℤ) :
    Nat.card (nearest n (n - a) (n - b)) = Nat.card (nearest n a b) := by
  let h (z : V) : V := (1 - z.1, 1 - z.2);
  have inv (z : V) : h (h z) = z := by ext <;> simp [h]
  have E (z : V) : z ∈ nearest n (n - a) (n - b) ↔ h z ∈ nearest n a b := by
    constructor
    · intro Z w; have H := Z (h w); rw [flip] at H; have V := flip n a b (h z);
      change d n (n - a) (n - b) (h (h z)) = _ at V; rw [inv] at V; linarith
    · intro Z w; have H := Z (h w); have A := flip n a b (h w); have B := flip n a b (h z);
      change d n (n - a) (n - b) (h (h w)) = _ at A;
      change d n (n - a) (n - b) (h (h z)) = _ at B; rw [inv] at A B; linarith
  exact Nat.card_congr ((show V ≃ V from ⟨h, h, inv, inv⟩).subtypeEquiv E)

private def vertex (a b c : ℕ) : Fin 3 → ℕ :=
  ![a, b, c]

private def highs (a b c : ℕ) : Finset (Fin 3) :=
  Finset.univ.filter fun i ↦ ∀ j, vertex a b c j ≤ vertex a b c i

private lemma highCount (a b c : ℕ) :
    (highs a b c).card =
      (if a = max a (max b c) then 1 else 0) + (if b = max a (max b c) then 1 else 0) +
        (if c = max a (max b c) then 1 else 0) :=
  by
  rw [highs, Finset.card_filter, Fin.sum_univ_three]; simp [vertex, Fin.forall_fin_succ];
  split_ifs <;> omega

private lemma numtri {n a b : ℕ} (N : 0 < n) (H : a + b ≤ n) :
    Nat.card (nearest n a b) = (highs (n - a - b) a b).card := by
  rw [tri (by exact_mod_cast N) (by positivity) (by positivity) (by exact_mod_cast H)];
  have I : Function.Injective code := by intro i j; fin_cases i <;> fin_cases j <;> decide
  have K (i : Fin 3) : (∀ j, bary n a b j ≤ bary n a b i) ↔ i ∈ highs (n - a - b) a b := by
    simp only [highs, Finset.mem_filter, Finset.mem_univ, true_and]; apply forall_congr';
    intro j; fin_cases i <;> fin_cases j <;> dsimp [vertex, bary] <;> omega
  let g (i : ↥(highs (n - a - b) a b)) :
    { z : V // ∃ i : Fin 3, z = code i ∧ ∀ j, bary n a b j ≤ bary n a b i } :=
    ⟨code i.val, ⟨i.val, rfl, (K i.val).mpr i.prop⟩⟩
  have G : Function.Bijective g :=
    ⟨fun i j H ↦ Subtype.ext (I (congrArg Subtype.val H)), fun ⟨z, i, E, P⟩ ↦
      ⟨⟨i, (K i).mp P⟩, Subtype.ext E.symm⟩⟩
  exact
    (Nat.card_congr (Equiv.ofBijective g G)).symm.trans
      (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])

private def dist0 (n a b : ℕ) : ℤ :=
  d n a b (code (if a ≤ n - a - b ∧ b ≤ n - a - b then 0 else if b ≤ a then 1 else 2))

private lemma mintri {n a b : ℕ} (N : 0 < n) (H : a + b ≤ n) :
    ∃ v ∈ nearest n a b, d n a b v = dist0 n a b := by
  let i : Fin 3 := if a ≤ n - a - b ∧ b ≤ n - a - b then 0 else if b ≤ a then 1 else 2;
  use code i; refine ⟨?_, rfl⟩;
  rw [tri (by exact_mod_cast N) (by positivity) (by positivity) (by exact_mod_cast H)];
  use i, rfl; intro j; dsimp [i]; split_ifs <;> fin_cases j <;> dsimp [bary] <;> omega

private def triangle (n a b : ℕ) : ℕ × ℕ :=
  if a + b ≤ n then (a, b) else (n - a, n - b)

private def depth (n a b : ℕ) : ℤ :=
  let p := triangle n a b;
  dist0 n p.1 p.2

private lemma mindepth {n a b : ℕ} (N : 0 < n) (A : a < n) (B : b < n) :
    ∃ v ∈ nearest n a b, d n a b v = depth n a b := by
  by_cases H : a + b ≤ n; · simpa [depth, triangle, H] using mintri N H
  obtain ⟨v, V, Y⟩ := mintri (a := n - a) (b := n - b) N (by omega); use (1 - v.1, 1 - v.2);
  rw [Nat.cast_sub A.le, Nat.cast_sub B.le] at V Y; constructor
  · intro w; have S := V (1 - w.1, 1 - w.2); change _ ≤ _ at S; rw [flip] at S;
    have R := flip (n : ℤ) a b (1 - v.1, 1 - v.2); simp at R; linarith
  · simp only [depth, triangle, ite_eq_right H]; rw [← Y];
    have R := flip (n : ℤ) a b (1 - v.1, 1 - v.2); simp at R; exact R.symm

private def rankN (n a b : ℕ) : ℕ :=
  let p := triangle n a b;
  (highs (n - p.1 - p.2) p.1 p.2).card

private lemma cardN {n a b : ℕ} (N : 0 < n) (A : a < n) (B : b < n) :
    Nat.card (nearest n a b) = rankN n a b := by
  by_cases H : a + b ≤ n; · simpa [rankN, triangle, H] using numtri N H
  have J := numtri (a := n - a) (b := n - b) N (by omega);
  rw [Nat.cast_sub A.le, Nat.cast_sub B.le, flipcard] at J; simpa [rankN, triangle, H] using J

private def twice (n a b : ℕ) : Prop :=
  (n < 3 * a ∧ 3 * a < 2 * n ∧ (b = (2 * n - 2 * a) % n ∨ b = a)) ∨
    (n < 3 * b ∧ 3 * b < 2 * n ∧ a = (2 * n - 2 * b) % n)

private def thrice (n a b : ℕ) : Prop :=
  a = b ∧ (3 * a = n ∨ 3 * a = 2 * n)

private lemma residues {n a : ℕ} (A : a < n) :
    (2 * n - 2 * a) % n =
      if a = 0 then 0 else if 2 * a ≤ n then n - 2 * a else 2 * n - 2 * a := by
  split_ifs with z h
  · subst a; simp
  · rw [show 2 * n - 2 * a = n + (n - 2 * a) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

private lemma r2 {n a b : ℕ} (A : a < n) (B : b < n) : rankN n a b = 2 ↔ twice n a b := by
  unfold rankN triangle twice;
  split_ifs <;> dsimp only <;> rw [highCount, residues A, residues B];
  all_goals split_ifs <;> omega

private lemma r3 {n a b : ℕ} (A : a < n) (B : b < n) : rankN n a b = 3 ↔ thrice n a b := by
  unfold rankN triangle thrice; split_ifs <;> dsimp only <;> rw [highCount];
  all_goals split_ifs <;> omega

private lemma rBound {n a b : ℕ} (A : a < n) (B : b < n) :
    rankN n a b = 1 ∨ rankN n a b = 2 ∨ rankN n a b = 3 := by
  unfold rankN triangle;
  split_ifs <;> dsimp only <;> rw [highCount]; all_goals split_ifs <;> omega

private abbrev Grid (n : ℕ) :=
  Fin n × Fin n

private abbrev jump (n x : ℕ) :=
  (2 * n - 2 * x) % n

private abbrev midx (n x : ℕ) :=
  n < 3 * x ∧ 3 * x < 2 * n

private def tiePoint {n : ℕ} (i : Fin 3) (a : Fin n) : Grid n :=
  let b : Fin n := ⟨jump n a.val, Nat.mod_lt _ (by have := a.isLt; omega)⟩;
  ![(a, b), (b, a), (a, a)] i

private lemma jm {n a : ℕ} (A : a < n) (M : midx n a) : ¬midx n (jump n a) := by
  unfold jump;
  rw [residues A]; dsimp [midx] at *; split_ifs <;> omega

private lemma ti {n : ℕ} (x y : Fin 3 × { a : Fin n // midx n a.val })
    (h : tiePoint x.1 x.2.val = tiePoint y.1 y.2.val) : x = y := by
  rcases x with ⟨i, a, A⟩; rcases y with ⟨j, b, B⟩;
  have P := congrArg (fun p : Grid n ↦ p.1.val) h;
  have Q := congrArg (fun p : Grid n ↦ p.2.val) h; have M := jm a.isLt A;
  have N := jm b.isLt B
  fin_cases i <;> fin_cases j <;> dsimp [tiePoint] at P Q ⊢ <;>
    first
    | (congr 1; apply Subtype.ext; apply Fin.ext; omega)
    | (exfalso; grind)

private lemma tietwo (n : ℕ) :
    Nat.card { p : Grid n // rankN n p.1.val p.2.val = 2 } =
      3 * ((2 * n + 2) / 3 - n / 3 - 1) := by
  let D := Fin 3 × { a : Fin n // midx n a.val }
  have reach (p : Grid n) : (∃ x : D, tiePoint x.1 x.2.val = p) ↔ twice n p.1.val p.2.val := by
    rcases p with ⟨a, b⟩; constructor
    · rintro ⟨⟨i, t, T⟩, E⟩; have X := congrArg Prod.fst E; have Y := congrArg Prod.snd E;
      fin_cases i <;> dsimp [tiePoint] at X Y <;> subst a <;> subst b <;> unfold twice <;>
          dsimp only <;>
        grind
    · rintro (⟨M, N, h | h⟩ | ⟨M, N, h⟩)
      · use (0, ⟨a, M, N⟩);
        apply Prod.ext <;> apply Fin.ext <;>
          first
          | rfl
          | exact h.symm
      · use (2, ⟨a, M, N⟩);
        apply Prod.ext <;> apply Fin.ext <;>
          first
          | rfl
          | exact h.symm
      · use (1, ⟨b, M, N⟩);
        apply Prod.ext <;> apply Fin.ext <;>
          first
          | rfl
          | exact h.symm
  let f (x : D) : { p : Grid n // rankN n p.1.val p.2.val = 2 } :=
    ⟨tiePoint x.1 x.2.val,
      (r2 (tiePoint x.1 x.2.val).1.isLt (tiePoint x.1 x.2.val).2.isLt).mpr
        ((reach _).mp ⟨x, rfl⟩)⟩
  have S : Function.Surjective f := by
    intro p;
    obtain ⟨v, E⟩ := (reach p.val).mpr ((r2 p.val.1.isLt p.val.2.isLt).mp p.prop);
    exact ⟨v, Subtype.ext E⟩
  let e : { a : Fin n // midx n a.val } ≃ Fin ((2 * n + 2) / 3 - n / 3 - 1) :=
    ⟨fun a ↦ ⟨a.val.val - n / 3 - 1, by obtain ⟨A, B⟩ := a.prop; omega⟩, fun i ↦
      ⟨⟨i.val + n / 3 + 1, by have H := i.isLt; omega⟩, by
        dsimp [midx]; have H := i.isLt;
        omega⟩,
      fun a ↦ Subtype.ext (Fin.ext (by obtain ⟨A, B⟩ := a.prop; dsimp; omega)), fun i ↦
      Fin.ext (by dsimp; omega)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨fun x y h ↦ ti x y (congrArg Subtype.val h), S⟩),
    Nat.card_prod, Nat.card_congr e, Nat.card_fin, Nat.card_fin]

private lemma tiethree (n : ℕ) (N : 0 < n) :
    Nat.card { p : Grid n // rankN n p.1.val p.2.val = 3 } = if 3 ∣ n then 2 else 0 := by
  split_ifs with D
  · obtain ⟨m, rfl⟩ := D;
    let f (i : Fin 2) : { p : Grid (3 * m) // rankN (3 * m) p.1.val p.2.val = 3 } :=
      let a : Fin (3 * m) := ⟨if i = 0 then m else 2 * m, by split <;> omega⟩;
      ⟨(a, a), (r3 a.isLt a.isLt).mpr ⟨rfl, by dsimp [a]; split <;> omega⟩⟩
    have I : Function.Injective f := by
      intro i j E;
      have Q := congrArg (fun p ↦ p.val.1.val) E;
      fin_cases i <;> fin_cases j <;> dsimp [f] at Q ⊢ <;> omega
    have S : Function.Surjective f := by
      rintro ⟨⟨a, b⟩, h⟩; obtain ⟨E, M | M⟩ := (r3 a.isLt b.isLt).mp h
      · use 0; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> dsimp [f] <;> omega
      · use 1; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> dsimp [f] <;> omega
    rw [← Nat.card_congr (Equiv.ofBijective f ⟨I, S⟩), Nat.card_fin]
  · apply Nat.card_eq_zero.mpr; left; constructor; rintro ⟨p, P⟩;
    obtain ⟨_, q | q⟩ := (r3 p.1.isLt p.2.isLt).mp P <;> omega

private def maxQ (n : ℕ) : ℕ :=
  let m := n / 3;
  if n = 1 then 0
  else
    if n % 3 = 0 then 3 * m ^ 2
    else if n % 3 = 1 then 3 * m ^ 2 + 1 else 3 * m ^ 2 + 3 * m + 1

private def farSides (n : ℕ) : ℕ × ℕ :=
  let m := n / 3;
  if n % 3 = 0 then (m, m) else if n % 3 = 1 then (m + 1, m - 1) else (m + 1, m)

private lemma qstrict {x y u v : ℕ} (A : x ≤ u) (B : y ≤ v) (h : x < u ∨ y < v) :
    q x y < q u v := by
  have C : (x : ℤ) * y ≤ u * v := by exact_mod_cast Nat.mul_le_mul A B
  dsimp [q]; rcases h with h | h
  · have H : (x : ℤ) ^ 2 < (u : ℤ) ^ 2 := by
      exact_mod_cast (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0))
    have H' : (y : ℤ) ^ 2 ≤ (v : ℤ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left B 2
    linarith
  · have H : (y : ℤ) ^ 2 < (v : ℤ) ^ 2 := by
      exact_mod_cast (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0))
    have H' : (x : ℤ) ^ 2 ≤ (u : ℤ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left A 2
    linarith

private lemma sector (n x y : ℕ) (N : 1 < n) (Y : y ≤ x) (X : 2 * x + y ≤ n) :
    q x y ≤ maxQ n ∧ (q x y = maxQ n ↔ (x, y) = farSides n) := by
  let m := n / 3; let j := n % 3; have M : n = 3 * m + j := by dsimp [m, j]; omega
  have J : j < 3 := Nat.mod_lt _ (by decide)
  have mk {A B : ℕ} (h : q A B = (maxQ n : ℤ)) (f : farSides n = (A, B))
    (strict : (x, y) ≠ (A, B) → q x y < q A B) :
    q x y ≤ maxQ n ∧ (q x y = maxQ n ↔ (x, y) = farSides n) := by
    rw [← h, f]; by_cases e : (x, y) = (A, B);
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp e; exact ⟨le_rfl, iff_of_true rfl rfl⟩
    exact ⟨(strict e).le, iff_of_false (strict e).ne e⟩
  have mov (a b : ℕ) (H : n = 2 * a + b) (G : a < x) : q x y < q a b := by
    let v := n - 2 * x; have I : y ≤ v := by dsimp [v]; omega
    have H' : (n : ℤ) = 2 * (a : ℤ) + b := by exact_mod_cast H
    have T : (v : ℤ) = (n : ℤ) - 2 * x := by
      dsimp [v]; rw [Nat.cast_sub (by omega)];
      push_cast; ring
    have Hx : (a : ℤ) < x := by exact_mod_cast G
    have Hp : 0 < (n : ℤ) - a - x := by
      have H : (a : ℤ) + x < n := by exact_mod_cast (show a + x < n by omega)
      linarith
    have L : q x y ≤ q x v := by
      by_cases e : y = v; · simp [e]
      exact (qstrict le_rfl I (Or.inr (lt_of_le_of_ne I e))).le
    apply L.trans_lt; dsimp [q]; rw [T];
    nlinarith only [mul_pos (sub_pos.mpr Hx) Hp, show ((b : ℤ) = (n : ℤ) - 2 * a) by linarith,
      show (b : ℤ) ^ 2 = ((n : ℤ) - 2 * a) ^ 2 by
        rw [show (b : ℤ) = (n : ℤ) - 2 * a by linarith]]
  have central (H : x ≤ m) : q x y ≤ q m m := by
    by_cases e : (x, y) = (m, m); · simp_all [Prod.ext_iff]
    exact
      (qstrict H (Y.trans H)
          (by by_contra! G; apply e; exact Prod.ext (by omega) (by omega))).le
  have r0 : n % 3 = j := rfl; have r1 : n / 3 = m := rfl
  interval_cases j
  · apply
      mk (A := m) (B := m) (by simp [maxQ, r0, r1, show n ≠ 1 by omega, q]; ring)
        (by simp [farSides, r0, r1]);
    intro E; by_cases P : x ≤ m;
    · apply qstrict P (Y.trans P); simp only [ne_eq, Prod.mk.injEq] at E; omega
    exact mov m m (by omega) (by omega)
  · have P : 1 ≤ m := by omega
    have T : (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) := by rw [Nat.cast_sub P]; norm_num
    apply
      mk (A := m + 1) (B := m - 1)
        (by
          simp only [maxQ, r0, r1, ite_eq_right (show n ≠ 1 by omega), q]
          norm_num [Nat.cast_sub P]; ring)
        (by simp [farSides, r0, r1]);
    intro E; rcases lt_trichotomy x (m + 1) with H | rfl | H
    · apply (central (by omega)).trans_lt; dsimp only [q]
      push_cast [Nat.cast_sub P]; ring_nf; omega
    · apply qstrict (u := m + 1) le_rfl (by omega); right; by_contra! G; apply E;
      congr 1; omega
    · exact mov _ _ (by omega) H
  · apply
      mk (A := m + 1) (B := m)
        (by simp [maxQ, r0, r1, show n ≠ 1 by omega, q]; ring)
        (by simp [farSides, r0, r1]);
    intro E; rcases lt_trichotomy x (m + 1) with H | rfl | H
    · apply (central (by omega)).trans_lt; apply qstrict (by omega) le_rfl (Or.inl (by omega))
    · apply qstrict (u := m + 1) le_rfl (by omega); right; by_contra! G; apply E;
      congr 1; omega
    · exact mov _ _ (by omega) H

private def farTri (n a b : ℕ) : Prop :=
  let A := (farSides n).1;
  let B := (farSides n).2;
  (a = A ∧ b = A) ∨ (a = A ∧ b = B) ∨ (a = B ∧ b = A)

private lemma triFar (n a b : ℕ) (N : 1 < n) (H : a + b ≤ n) :
    dist0 n a b ≤ maxQ n ∧ (dist0 n a b = maxQ n ↔ farTri n a b) := by
  let c := n - a - b; have E : a + b + c = n := by dsimp [c]; omega
  have C : (c : ℤ) = n - a - b := by
    have J := congrArg (fun x : ℕ ↦ (x : ℤ)) E;
    push_cast at J; linarith
  let A := (farSides n).1; let B := (farSides n).2;
  have P : n = 2 * A + B ∧ B ≤ A := by dsimp [A, B, farSides]; split_ifs <;> dsimp <;> omega
  have perm (u x y : ℕ) (M : u + x + y = n) (hx : x ≤ u) (hy : y ≤ x) :
    q x y ≤ maxQ n ∧ (q x y = maxQ n ↔ x = A ∧ y = B ∧ u = A) := by
    obtain ⟨h, K⟩ := sector n x y N hy (by omega); rw [Prod.ext_iff] at K;
    refine ⟨h, K.trans ?_⟩; change (x = A ∧ y = B) ↔ _; omega
  have QA : d n a b (code 0) = q a b := by simp [d, q, code]
  have QB : d n a b (code 1) = q c b := by dsimp [d, code, q]; rw [C]; ring
  have QC : d n a b (code 2) = q a c := by dsimp [d, code, q]; rw [C]; ring
  have comm (u v : ℕ) : q u v = q v u := by dsimp [q]; ring
  dsimp only [dist0, farTri];
  change _ ≤ _ ∧ (_ = _ ↔ a = A ∧ b = A ∨ a = A ∧ b = B ∨ a = B ∧ b = A);
  change
    (let u := d (n : ℤ) a b (code (if a ≤ c ∧ b ≤ c then 0 else if b ≤ a then 1 else 2));
    u ≤ maxQ n ∧ (u = maxQ n ↔ _));
  dsimp only; split_ifs with U V
  · rw [QA]; rcases le_total b a with K | K
    · have T := perm c a b (by omega) U.1 K; omega
    · rw [comm]; have T := perm c b a (by omega) U.2 K; omega
  · rw [QB]; rcases le_total b c with K | K
    · have T := perm a c b (by omega) (by omega) K; omega
    · rw [comm]; have T := perm a b c (by omega) V K; omega
  · rw [QC]; rcases le_total c a with K | K
    · have T := perm b a c (by omega) (by omega) K; omega
    · rw [comm]; have T := perm b c a (by omega) (by omega) K; omega

private def neg0 (n a : ℕ) :=
  if a = 0 then 0 else n - a

private def farSet (n : ℕ) : Finset (ℕ × ℕ) :=
  let A := (farSides n).1;
  let B := (farSides n).2;
  let C := neg0 n A;
  let D := neg0 n B;
  {(A, A), (A, B), (B, A), (C, C), (C, D), (D, C)}

private lemma reflectLower {n a b x y : ℕ} (H : n = 2 * x + y) (P : y ≤ x) (X : 0 < x)
    (A : a < n) (B : b < n) (L : a + b ≤ n) :
    ((a = x ∧ b = x) ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)) ↔
      ((a = x ∧ b = x) ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)) ∨
        ((a = neg0 n x ∧ b = neg0 n x) ∨
          (a = neg0 n x ∧ b = neg0 n y) ∨ (a = neg0 n y ∧ b = neg0 n x)) :=
  by simp only [neg0, ite_eq_right (by omega : x ≠ 0)]; split_ifs <;> omega

private lemma reflectUpper {n a b x y : ℕ} (H : n = 2 * x + y) (P : y ≤ x) (X : 0 < x)
    (A : a < n) (B : b < n) (L : n < a + b) :
    ((n - a = x ∧ n - b = x) ∨ (n - a = x ∧ n - b = y) ∨ (n - a = y ∧ n - b = x)) ↔
      ((a = x ∧ b = x) ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)) ∨
        ((a = neg0 n x ∧ b = neg0 n x) ∨
          (a = neg0 n x ∧ b = neg0 n y) ∨ (a = neg0 n y ∧ b = neg0 n x)) := by
  have A0 : 0 < a := by omega
  have B0 : 0 < b := by omega
  have NX : n - x > 0 := by omega
  by_cases Z : y = 0
  · subst y; simp only [neg0, ite_eq_right (by omega : x ≠ 0), ite_true];
    constructor
    · rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega
    · rintro ((⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩)) <;> omega
  · simp only [neg0, ite_eq_right (by omega : x ≠ 0), ite_eq_right Z]; constructor
    · rintro (⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩)
      · right; left; constructor <;> omega
      · right; right; left; constructor <;> omega
      · right; right; right; constructor <;> omega
    · rintro ((⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) | (⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩))
      · omega
      · omega
      · omega
      · left; constructor <;> omega
      · right; left; constructor <;> omega
      · right; right; constructor <;> omega

private lemma gridFar {n a b : ℕ} (N : 1 < n) (A : a < n) (B : b < n) :
    depth n a b ≤ maxQ n ∧ (depth n a b = maxQ n ↔ (a, b) ∈ farSet n) := by
  have h :
    n = 2 * (farSides n).1 + (farSides n).2 ∧
      (farSides n).2 ≤ (farSides n).1 ∧ 0 < (farSides n).1 :=
    by simp only [farSides]; split_ifs <;> dsimp <;> omega
  dsimp only [depth, triangle]; split_ifs with H
  · obtain ⟨D, T⟩ := triFar n a b N H; refine ⟨D, T.trans ?_⟩
    simpa only [farTri, farSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      or_assoc] using reflectLower h.1 h.2.1 h.2.2 A B H
  · obtain ⟨D, T⟩ := triFar n (n - a) (n - b) N (by omega); refine ⟨D, T.trans ?_⟩
    simpa only [farTri, farSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      or_assoc] using reflectUpper h.1 h.2.1 h.2.2 A B (by omega)

private lemma farCt {n : ℕ} (N : 1 < n) :
    (farSet n).card = if 3 ∣ n then 2 else if n = 2 ∨ n = 4 then 3 else 6 := by
  let a := (farSides n).1; let b := (farSides n).2;
  have H : n = 2 * a + b ∧ b ≤ a ∧ 0 < a := by
    dsimp [a, b, farSides];
    split_ifs <;> dsimp <;> omega
  have Z : a = b ↔ 3 ∣ n := by dsimp [a, b, farSides]; split_ifs <;> dsimp <;> omega
  have K : b = 0 ↔ n = 2 ∨ n = 4 := by dsimp [b, farSides]; split_ifs <;> dsimp <;> omega
  change
    ({(a, a), (a, b), (b, a), (neg0 n a, neg0 n a), (neg0 n a, neg0 n b),
            (neg0 n b, neg0 n a)} :
          Finset _).card =
      _
  by_cases eq : a = b
  · rw [ite_eq_left (Z.mp eq), ← eq];
    simp only [neg0, ite_eq_right (by omega : a ≠ 0), Finset.insert_idem];
    simp [show a ≠ n - a by omega]
  · rw [ite_eq_right (fun h ↦ eq (Z.mpr h))]; by_cases e : b = 0
    · rw [ite_eq_left (K.mp e), e, neg0, neg0, ite_eq_left rfl,
        ite_eq_right (by omega : a ≠ 0)];
      rw [show n - a = a by omega];
      simp [Prod.mk.injEq, show a ≠ 0 by omega,
        show 0 ≠ a by omega]
    · rw [ite_eq_right (fun h ↦ e (K.mpr h))];
      simp only [neg0, ite_eq_right (by omega : a ≠ 0), ite_eq_right e];
      simp [Finset.card_insert_eq_ite, Prod.mk.injEq]; split_ifs <;> omega

private lemma full {n : ℕ} (N : 1 < n) :
    Nat.card { p : Grid n // depth n p.1.val p.2.val = maxQ n } = (farSet n).card := by
  have h (a : ℕ × ℕ) (H : a ∈ farSet n) : a.1 < n ∧ a.2 < n := by
    dsimp [farSet, farSides, neg0] at H;
    split_ifs at H <;> simp only [Finset.mem_insert, Finset.mem_singleton] at H <;>
          rcases H with rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp <;>
      omega
  let f : { p : Grid n // depth n p.1.val p.2.val = maxQ n } ≃ ↥(farSet n) :=
    ⟨fun p ↦ ⟨(p.val.1.val, p.val.2.val), (gridFar N p.val.1.isLt p.val.2.isLt).2.mp p.prop⟩,
      fun p ↦
      ⟨(⟨p.val.1, (h _ p.prop).1⟩, ⟨p.val.2, (h _ p.prop).2⟩),
        (gridFar N (h _ p.prop).1 (h _ p.prop).2).2.mpr p.prop⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (Nat.card_congr f).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])

private lemma smallOne (a b : Fin 1) : depth 1 a.val b.val = 0 := by
  fin_cases a; fin_cases b;
  decide

end HexGrid
open HexGrid

/-- **Nearest-point ties and maximum distance on the hexagonal division grid.**

Use the squared length $Q(x,y)=x^2+xy+y^2$. For $n\ge1$ take the $n^2$ division points
of the lattice modulo its integer translations. Exactly $3(\lceil2n/3\rceil-\lfloor n/3\rfloor-1)$
points have two nearest lattice points. Exactly two have three if three divides $n$;
otherwise none have three. Every remaining point has one nearest point.
For $n=3m,3m+1,3m+2$ the greatest squared distance multiplied by $n^2$ is respectively
$3m^2,3m^2+1,3m^2+3m+1$, except that for $n=1$ it is zero. The number attaining the
maximum is one for $n=1$, two for $3\mid n$, three for $n=2,4$, and six otherwise.

Source: H. W. Lenstra, Jr., [Lattices](https://library.slmath.org/books/Book44/files/06hwl.pdf#page=20),
§9, p. 146. The source gives the nearest-point cell of a reduced binary form. The exact
finite grid counts and extrema are derived here. -/
public theorem hexagonal_nearest_ties_and_deepest_division_points (n : ℕ) (N : 0 < n) :
    let G := Fin n × Fin n;
    let d (p : G) (z : ℤ × ℤ) :=
      let a : ℤ := p.1.val - (n : ℤ) * z.1;
      let b : ℤ := p.2.val - (n : ℤ) * z.2;
      a ^ 2 + a * b + b ^ 2
    let near (p : G) := {z : ℤ × ℤ | ∀ w : ℤ × ℤ, d p z ≤ d p w};
    let size (p : G) := Nat.card (near p)
    let m := n / 3;
    let maxq : ℕ :=
      if n = 1 then 0
      else
        if n % 3 = 0 then 3 * m ^ 2
        else if n % 3 = 1 then 3 * m ^ 2 + 1 else 3 * m ^ 2 + 3 * m + 1
    (∀ p : G, size p = 1 ∨ size p = 2 ∨ size p = 3) ∧
      Nat.card { p : G // size p = 2 } = 3 * ((2 * n + 2) / 3 - n / 3 - 1) ∧
        Nat.card { p : G // size p = 3 } = (if 3 ∣ n then 2 else 0) ∧
          ∃ D : G → ℤ,
            (∀ p : G, ∃ z ∈ near p, d p z = D p) ∧
              IsGreatest (Set.range D) (maxq : ℤ) ∧
                Nat.card { p : G // D p = maxq } =
                  (if n = 1 then 1
                  else if 3 ∣ n then 2 else if n = 2 ∨ n = 4 then 3 else 6) := by
  have ct (p : Grid n) : Nat.card (nearest n p.1.val p.2.val) = rankN n p.1.val p.2.val :=
    cardN N p.1.isLt p.2.isLt
  let D (p : Grid n) := depth n p.1.val p.2.val
  have bound (p : Grid n) :
    let k := Nat.card (nearest n p.1.val p.2.val);
    k = 1 ∨ k = 2 ∨ k = 3 :=
    by dsimp only; rw [ct p]; exact rBound p.1.isLt p.2.isLt
  refine ⟨bound, ?_, ?_, D, fun p ↦ mindepth N p.1.isLt p.2.isLt, ?_⟩
  · change Nat.card { p : Grid n // Nat.card (nearest n p.1.val p.2.val) = 2 } = _;
    simp_rw [ct]; exact tietwo n
  · change Nat.card { p : Grid n // Nat.card (nearest n p.1.val p.2.val) = 3 } = _;
    simp_rw [ct]; exact tiethree n N
  · by_cases o : n = 1
    · subst n; have M : maxQ 1 = 0 := by decide
      change
        IsGreatest (Set.range D) (maxQ 1 : ℤ) ∧ Nat.card { p : Grid 1 // D p = maxQ 1 } = 1
      constructor
      · refine ⟨⟨(0, 0), by decide⟩, ?_⟩; rintro x ⟨p, rfl⟩; exact (smallOne ..).le
      · have H : ∀ p : Grid 1, D p = maxQ 1 := fun p ↦ (smallOne ..).trans (by decide);
        simp only [H, Nat.card_subtype_true, Nat.card_prod, Nat.card_fin]
    · have O : 1 < n := by omega
      have h : Nat.card { p : Grid n // D p = maxQ n } = _ := (full O).trans (farCt O)
      have P : 0 < Nat.card { p : Grid n // D p = maxQ n } := by rw [h]; split_ifs <;> decide
      have X := Nat.card_pos_iff.mp P; obtain ⟨⟨p, Y⟩⟩ := X.1;
      refine
        ⟨⟨⟨p, Y⟩, ?_⟩, by
          change Nat.card { p : Grid n // D p = maxQ n } = (if n = 1 then 1 else _);
          rw [ite_eq_right o]; exact h⟩;
      rintro _ ⟨p, rfl⟩; exact (gridFar O p.1.isLt p.2.isLt).1

end MetaMathlibExt
