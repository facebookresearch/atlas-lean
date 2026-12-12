/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib

/-! # Dyadic brackets for smooth integer counts -/
namespace MetaMathlibExt
namespace DyadicSmooth
noncomputable section
open Finset Polynomial
private def primes (y : ℕ) : Finset ℕ :=
  (range (y + 1)).filter Nat.Prime

private abbrev I (y : ℕ) :=
  ↥(primes y)

private abbrev V (X y : ℕ) :=
  I y → Fin (Nat.log 2 X + 1)

private lemma ip {y : ℕ} (i : I y) : Nat.Prime i.val :=
  (mem_filter.mp i.prop).2

private def val {X y : ℕ} (v : V X y) : ℕ :=
  ∏ i, i.val ^ (v i).val

private def total {X y : ℕ} (v : V X y) : ℕ :=
  ∑ i, (v i).val

private def cost {X y : ℕ} (w : ℕ → ℕ) (v : V X y) : ℕ :=
  ∑ i, w i.val * (v i).val

private def limit (X M : ℕ) :=
  Nat.log 2 ((2 * X + 1) ^ M) - M

private def lower (M p : ℕ) :=
  Nat.log 2 (p ^ M)

private def upper (M p : ℕ) :=
  Nat.clog 2 (p ^ M)

private def count (X y M : ℕ) (w : ℕ → ℕ) : ℕ :=
  ((univ : Finset (V X y)).filter (fun v ↦ cost w v ≤ limit X M)).card

private lemma cutoff {X M s : ℕ} (H : 0 < X) :
    s ≤ limit X M ↔ (2 : ℕ) ^ (M + s) ≤ (2 * X + 1) ^ M := by
  have pos : 0 < (2 * X + 1) ^ M := by positivity
  have t : (2 : ℕ) ^ M ≤ (2 * X + 1) ^ M := Nat.pow_le_pow_left (by omega) _;
  have h : M ≤ Nat.log 2 ((2 * X + 1) ^ M) :=
    (Nat.le_log_iff_pow_le (by decide) pos.ne').mpr t
  rw [← Nat.le_log_iff_pow_le (by decide) pos.ne']; dsimp only [limit]; omega

private lemma valPos {X y : ℕ} (v : V X y) : 0 < val v :=
  Finset.prod_pos (fun i _ ↦ pow_pos (ip i).pos _)

private lemma valFac {X y : ℕ} (v : V X y) (p : ℕ) :
    (val v).factorization p = ∑ i : I y, if i.val = p then (v i).val else 0 := by
  rw [val, Nat.factorization_prod (fun i _ ↦ pow_ne_zero _ (ip i).ne_zero),
    Finset.sum_apply'];
  apply sum_congr rfl; intro i _; rw [Nat.factorization_pow, (ip i).factorization];
  by_cases E : i.val = p <;> simp [E]

private lemma valEntry {X y : ℕ} (v : V X y) (i : I y) :
    (val v).factorization i.val = (v i).val := by
  rw [valFac, Finset.sum_eq_single i]
  · simp
  · intro j _ h; rw [ite_eq_right (fun e ↦ h (Subtype.ext e))]
  · simp

private lemma smoothCount (X y : ℕ) :
    ((univ : Finset (V X y)).filter (fun v ↦ val v ≤ X)).card =
      (Nat.smoothNumbersUpTo X (y + 1)).card := by
  classical
  let U := (univ : Finset (V X y)).filter (fun v ↦ val v ≤ X);
  let S := Nat.smoothNumbersUpTo X (y + 1)
  have F (v : ↥U) : val v.val ∈ S := by
    rw [Nat.mem_smoothNumbersUpTo, Nat.mem_smoothNumbers']; use (mem_filter.mp v.prop).2;
    intro p P D; by_contra! H
    have n := P.factorization_pos_of_dvd (valPos v.val).ne' D; rw [valFac] at n;
    have Z : ∀ i : I y, i.val ≠ p := by
      intro i e;
      have L := mem_range.mp (mem_filter.mp i.prop).1; omega
    simp [Z] at n
  let f (v : ↥U) : ↥S := ⟨val v.val, F v⟩
  have inj : Function.Injective f := by
    intro a b E; apply Subtype.ext; funext i;
    apply Fin.ext; rw [← valEntry, ← valEntry];
    exact congrArg (fun n : ↥S ↦ n.val.factorization i.val) E
  have sur : Function.Surjective f := by
    rintro ⟨n, H⟩; obtain ⟨N, Sm⟩ := Nat.mem_smoothNumbersUpTo.mp H;
    have n0 : 0 < n := Nat.pos_of_ne_zero (Nat.mem_smoothNumbers.mp Sm).1;
    have X0 : 0 < X := n0.trans_le N
    have L (i : I y) : n.factorization i.val ≤ Nat.log 2 X := by
      apply (Nat.le_log_iff_pow_le (by decide) X0.ne').mpr;
      exact
        (Nat.pow_le_pow_left (ip i).two_le _).trans
          ((Nat.le_of_dvd n0 (Nat.ordProj_dvd _ _)).trans N)
    let v : V X y := fun i ↦ ⟨n.factorization i.val, by have := L i; omega⟩;
    have P : n.primeFactors ⊆ primes y := by
      intro p I;
      have ⟨A, B, _⟩ := Nat.mem_primeFactors.mp I; apply mem_filter.mpr;
      exact ⟨mem_range.mpr ((Nat.mem_smoothNumbers'.mp Sm) p A B), A⟩
    have E : val v = n := by
      change (∏ i : I y, i.val ^ n.factorization i.val) = n;
      rw [←
        Finset.prod_subtype (primes y) (by intro i; rfl) (fun i : ℕ ↦ i ^ n.factorization i),
        ←
        Finset.prod_subset P
          (by
            intro i _ ni;
            have Z : n.factorization i = 0 := by
              apply Finsupp.notMem_support_iff.mp;
              simpa only [Nat.support_factorization] using ni
            simp [Z])];
      exact (Nat.prod_primeFactors_pow_factorization n0.ne').symm
    exact ⟨⟨v, mem_filter.mpr ⟨mem_univ _, E ▸ N⟩⟩, Subtype.ext E⟩
  exact
    Fintype.card_congr (Equiv.ofBijective f ⟨inj, sur⟩) |>.trans (Fintype.card_coe S) |>
      (fun h ↦ (Fintype.card_coe U).symm.trans h)

private lemma mulBound {X y : ℕ} (v : V X y) (w g : ℕ → ℕ)
    (h : ∀ i : I y, w i.val ≤ g i.val) : cost w v ≤ cost g v :=
  Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (h i)

private lemma prodBound {X y : ℕ} (v : V X y) (a b : ℕ → ℕ)
    (h : ∀ i : I y, a i.val ≤ b i.val) :
    (∏ i : I y, (a i.val) ^ (v i).val) ≤ ∏ i : I y, (b i.val) ^ (v i).val :=
  Finset.prod_le_prod fun i _ ↦ Nat.pow_le_pow_left (h i) _

private lemma powers {X y : ℕ} (v : V X y) (w : ℕ → ℕ) :
    (2 : ℕ) ^ cost w v = ∏ i : I y, (2 ^ w i.val) ^ (v i).val := by
  simp only [cost, ← pow_mul, prod_pow_eq_pow_sum]

private lemma valpow {X y : ℕ} (v : V X y) (M : ℕ) :
    (val v) ^ M = ∏ i : I y, (i.val ^ M) ^ (v i).val := by
  simp only [val, ← prod_pow];
  apply prod_congr rfl; intro i _; rw [pow_right_comm]

private lemma prodTwo {X y : ℕ} (v : V X y) :
    (∏ i : I y, (2 : ℕ) ^ (v i).val) = 2 ^ total v :=
  prod_pow_eq_pow_sum ..

private lemma costs {X y : ℕ} (v : V X y) (M : ℕ) :
    2 ^ cost (lower M) v ≤ (val v) ^ M ∧
      (val v) ^ M ≤ 2 ^ cost (upper M) v ∧
        2 ^ cost (upper M) v ≤ 2 ^ total v * (val v) ^ M ∧
          (val v) ^ M ≤ 2 ^ total v * 2 ^ cost (lower M) v := by
  rw [powers, powers, valpow, ← prodTwo, ← prod_mul_distrib, ← prod_mul_distrib];
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact
      prodBound v (fun p ↦ 2 ^ lower M p) (fun p ↦ p ^ M)
        (fun i ↦ Nat.pow_log_le_self 2 (pow_ne_zero M (ip i).ne_zero))
  · exact
      prodBound v (fun p ↦ p ^ M) (fun p ↦ 2 ^ upper M p)
        (fun i ↦ Nat.le_pow_clog (by decide : 1 < 2) _)
  · simp_rw [← mul_pow]; apply prodBound v (fun p ↦ 2 ^ upper M p) (fun p ↦ 2 * p ^ M);
    intro i; let a := i.val ^ M; have P : 0 < a := pow_pos (ip i).pos _
    have L : Nat.clog 2 a ≤ Nat.log 2 a + 1 :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_pow_succ_log_self (by decide) _).le
    change 2 ^ Nat.clog 2 a ≤ 2 * a; apply (Nat.pow_le_pow_right (by decide) L).trans;
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 P.ne')
  · simp_rw [← mul_pow]; apply prodBound v (fun p ↦ p ^ M) (fun p ↦ 2 * 2 ^ lower M p);
    intro i; have H := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (i.val ^ M);
    dsimp [lower]; rw [pow_succ] at H; omega

private lemma totalTrue {X y : ℕ} (v : V X y) (H : val v ≤ X) : total v ≤ Nat.log 2 X := by
  apply (Nat.le_log_iff_pow_le (by decide) (by have := valPos v; omega)).mpr; rw [← prodTwo];
  exact (prodBound v (fun _ ↦ 2) id (fun i ↦ (ip i).two_le)).trans H

private lemma totalUpper {X y M : ℕ} (v : V X y) (X0 : 0 < X) (M0 : 0 < M)
    (U : cost (lower M) v ≤ limit X M) : total v ≤ Nat.log 2 X := by
  have J : M * total v ≤ cost (lower M) v := by
    dsimp [total, cost]; rw [Finset.mul_sum];
    apply sum_le_sum; intro i _; apply Nat.mul_le_mul_right;
    apply (Nat.le_log_iff_pow_le (by decide) (pow_ne_zero _ (ip i).ne_zero)).mpr;
    exact Nat.pow_le_pow_left (ip i).two_le _
  have H : (2 ^ (1 + total v) : ℕ) ^ M ≤ (2 * X + 1) ^ M := by
    rw [← pow_mul, show (1 + total v) * M = M + M * total v by ring];
    exact
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left J M)).trans ((cutoff X0).mp U)
  have L : 2 ^ (1 + total v) ≤ 2 * X + 1 := (Nat.pow_le_pow_iff_left M0.ne').mp H;
  rw [pow_add, pow_one] at L; apply (Nat.le_log_iff_pow_le (by decide) X0.ne').mpr; omega

private lemma bracket {X y M : ℕ} (X0 : 0 < X) (M0 : 0 < M) (v : V X y) :
    (cost (upper M) v ≤ limit X M → val v ≤ X) ∧ (val v ≤ X → cost (lower M) v ≤ limit X M) := by
  obtain ⟨L, U, _, _⟩ := costs v M; constructor
  · intro H;
    have J : (2 * val v) ^ M ≤ (2 * X + 1) ^ M := by
      rw [mul_pow];
      apply (Nat.mul_le_mul_left _ U).trans; rw [← pow_add]; exact (cutoff X0).mp H
    have := (Nat.pow_le_pow_iff_left M0.ne').mp J; omega
  · intro H; apply (cutoff X0).mpr; rw [pow_add]; apply (Nat.mul_le_mul_left _ L).trans;
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _

private lemma doubled {X y M : ℕ} (X0 : 0 < X) (v : V X y) :
    (cost (upper M) v ≤ limit X M → cost (upper (2 * M)) v ≤ limit X (2 * M)) ∧
      (cost (lower (2 * M)) v ≤ limit X (2 * M) → cost (lower M) v ≤ limit X M) := by
  have cu : cost (upper (2 * M)) v ≤ 2 * cost (upper M) v := by
    dsimp [cost]; rw [mul_sum];
    apply sum_le_sum; intro i _; rw [← mul_assoc]; apply Nat.mul_le_mul_right;
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr;
    rw [mul_comm 2 M, pow_mul, mul_comm 2 (upper M i.val), pow_mul];
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
  have bl : 2 * cost (lower M) v ≤ cost (lower (2 * M)) v := by
    dsimp [cost]; rw [mul_sum];
    apply sum_le_sum; intro i _; rw [← mul_assoc]; apply Nat.mul_le_mul_right;
    apply (Nat.le_log_iff_pow_le (by decide) (pow_ne_zero _ (ip i).ne_zero)).mpr;
    rw [mul_comm 2 M, pow_mul i.val M 2, mul_comm 2 (lower M i.val),
      pow_mul 2 (lower M i.val) 2];
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (pow_ne_zero _ (ip i).ne_zero)) _
  constructor
  · intro H; apply (cutoff X0).mpr
    calc
      _ ≤ 2 ^ (2 * (M + cost (upper M) v)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by
        rw [mul_comm 2 M, pow_mul (2 * X + 1) M 2, mul_comm 2 (M + _), pow_mul 2 (M + _) 2];
        exact Nat.pow_le_pow_left ((cutoff X0).mp H) _
  · intro H; apply (cutoff X0).mpr; apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp;
    rw [← pow_mul, ← pow_mul];
    apply
      (Nat.pow_le_pow_right (by decide)
          (show (M + cost (lower M) v) * 2 ≤ 2 * M + cost (lower (2 * M)) v by omega)).trans;
    simpa [Nat.mul_comm M 2] using (cutoff X0).mp H

private lemma collapse {X y M : ℕ} (X0 : 0 < X) (M0 : 0 < M)
    (C : 2 ^ (Nat.log 2 X) * (2 * X + 1) ^ M < (2 * X + 2) ^ M) (v : V X y) :
    (val v ≤ X → cost (upper M) v ≤ limit X M) ∧ (cost (lower M) v ≤ limit X M → val v ≤ X) := by
  let h := Nat.log 2 X; let A := 2 * X + 1; let B := 2 * X + 2;
  have P : 0 < A ^ M := by dsimp [A]; positivity
  have T : (2 * X) ^ M * B ^ M ≤ A ^ M * A ^ M := by
    rw [← mul_pow, ← mul_pow];
    apply Nat.pow_le_pow_left; dsimp [A, B]; nlinarith
  have D : 2 ^ h * (2 * X) ^ M ≤ A ^ M := by
    apply (mul_le_mul_iff_right₀ P).mp
    calc
      _ = (2 * X) ^ M * (2 ^ h * A ^ M) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ C.le).trans T
  obtain ⟨_, _, L, U⟩ := costs v M; constructor
  · intro H; apply (cutoff X0).mpr; rw [pow_add]
    calc
      _ ≤ 2 ^ M * (2 ^ h * X ^ M) :=
        Nat.mul_le_mul_left _
          (L.trans
            (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (totalTrue v H))
              (Nat.pow_le_pow_left H _)))
      _ = 2 ^ h * (2 * X) ^ M := by rw [mul_pow]; ring
      _ ≤ _ := D
  · intro H;
    have V : (2 * val v) ^ M < B ^ M := by
      rw [mul_pow]
      calc
        _ ≤ 2 ^ M * (2 ^ h * 2 ^ cost (lower M) v) :=
          Nat.mul_le_mul_left _
            (U.trans
              (Nat.mul_le_mul_right _
                (Nat.pow_le_pow_right (by decide) (totalUpper v X0 M0 H))))
        _ = 2 ^ h * 2 ^ (M + cost (lower M) v) := by rw [pow_add]; ring
        _ < _ := (Nat.mul_le_mul_left _ ((cutoff X0).mp H)).trans_lt C
    have Q : 2 * val v < B := (Nat.pow_lt_pow_iff_left M0.ne').mp V; dsimp [B] at Q; omega

private lemma coefficient {X y M : ℕ} (w : ℕ → ℕ) :
    let D := limit X M;
    let h := Nat.log 2 X;
    count X y M w =
      ((∑ s ∈ range (D + 1), (Polynomial.X : ℕ[X]) ^ s) *
            ∏ i : I y, ∑ e : Fin (h + 1), (Polynomial.X : ℕ[X]) ^ (w i.val * e.val)).coeff
        D := by
  classical
  intro D h; let z : ℕ[X] := Polynomial.X; let g : ℕ[X] := ∑ s ∈ range (D + 1), z ^ s
  have C (e : ℕ) : g.coeff e = if e ≤ D then 1 else 0 := by
    dsimp [g, z];
    rw [Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_X_pow]; rw [Finset.sum_ite_eq];
    simp
  change _ = (g * _).coeff D;
  rw [Fintype.prod_sum, Finset.mul_sum, Polynomial.finsetSum_coeff]; dsimp only [count];
  rw [Finset.card_filter]; apply sum_congr rfl; intro v _;
  rw [prod_pow_eq_pow_sum, Polynomial.coeff_mul_X_pow'];
  change
    (if cost w v ≤ D then 1 else 0) = (if cost w v ≤ D then g.coeff (D - cost w v) else 0);
  rw [C, ite_eq_left (Nat.sub_le ..)]

private lemma eventuallyBound (X : ℕ) :
    ∃ k : ℕ, 2 ^ Nat.log 2 X * (2 * X + 1) ^ (2 ^ k) < (2 * X + 2) ^ (2 ^ k) := by
  let A : ℚ := 2 * (X : ℚ) + 1; let B : ℚ := 2 * (X : ℚ) + 2;
  have P : 0 < A := by dsimp [A]; positivity
  have G : 1 < B / A := (one_lt_div P).mpr (by dsimp [A, B]; linarith)
  obtain ⟨k, K⟩ := pow_unbounded_of_one_lt ((2 : ℚ) ^ Nat.log 2 X) G;
  have J :=
    K.trans_le (pow_le_pow_right₀ G.le (Nat.lt_pow_self (n := k) (by decide : 1 < 2)).le);
  rw [div_pow, lt_div_iff₀ (pow_pos P _)] at J; use k; dsimp only [A, B] at J;
  exact_mod_cast J

private lemma package (X y M : ℕ) (XP : 0 < X) (MP : 0 < M) :
    let T := (Nat.smoothNumbersUpTo X (y + 1)).card
    count X y M (upper M) ≤ T ∧
      T ≤ count X y M (lower M) ∧
        count X y M (upper M) ≤ count X y (2 * M) (upper (2 * M)) ∧
          count X y (2 * M) (lower (2 * M)) ≤ count X y M (lower M) ∧
            (2 ^ Nat.log 2 X * (2 * X + 1) ^ M < (2 * X + 2) ^ M →
              count X y M (upper M) = T ∧ count X y M (lower M) = T) := by
  dsimp only; rw [← smoothCount X y];
  have le (a b : V X y → Prop) [DecidablePred a] [DecidablePred b] (H : ∀ v, a v → b v) :
    (univ.filter a).card ≤ (univ.filter b).card :=
    Finset.card_le_card
      (by intro v V; exact mem_filter.mpr ⟨mem_univ _, H _ (mem_filter.mp V).2⟩)
  have A := le _ _ (fun v ↦ (bracket XP MP v).1);
  have B := le _ _ (fun v ↦ (bracket XP MP v).2);
  refine ⟨A, B, le _ _ (fun v ↦ (doubled XP v).1), le _ _ (fun v ↦ (doubled XP v).2), ?_⟩;
  intro C;
  exact
    ⟨le_antisymm A (le _ _ (fun v ↦ (collapse XP MP C v).1)),
      le_antisymm (le _ _ (fun v ↦ (collapse XP MP C v).2)) B⟩

end
end DyadicSmooth
open DyadicSmooth Finset Polynomial

/-- **Dyadic brackets for exact smooth-number counts.**

Fix positive integers $X,M$ and a prime cutoff $y\ge2$. For each prime up to $y$, round
$M\log_2 p$ upward or downward to an integer weight and put
$D=\lfloor M\log_2(X+1/2)\rfloor$. The number of exponent vectors with weighted sum at
most $D$ gives a lower bound on the smooth count for upward weights and an upper bound
for downward weights. Doubling the scale nests the bounds.
Both are exact if $2^{\lfloor\log_2 X\rfloor}(2X+1)^M < (2X+2)^M$, a condition reached
by some power-of-two scale. A geometric factor for each prime and a slack variable give
the two counts as polynomial coefficients. Exponents through $\lfloor\log_2 X\rfloor$
suffice; the weights and cutoff can be computed using only powers and integer logarithms.

Source: A. Granville, [Smooth numbers: computational number theory and beyond](https://dms.umontreal.ca/~andrew/PDF/msrire.pdf#page=42),
MSRI Publications 44 (2008), §5.8, p. 308. The rounded weights and coefficient bounds
come from Bernstein's method in the survey. The nested bounds and stopping rule are derived here. -/
public theorem dyadic_brackets_for_smooth_integer_counts (X y : ℕ) (XP : 0 < X) (_y : 2 ≤ y) :
    let P : Finset ℕ := (range (y + 1)).filter Nat.Prime;
    let h := Nat.log 2 X;
    let D (M : ℕ) := Nat.log 2 ((2 * X + 1) ^ M) - M
    let weight (M : ℕ) (up : Bool) (p : ℕ) :=
      if up then Nat.clog 2 (p ^ M) else Nat.log 2 (p ^ M)
    let C (M : ℕ) (up : Bool) :=
      ((univ : Finset (↥P → Fin (h + 1))).filter fun v ↦
          (∑ i : ↥P, weight M up i.val * (v i).val) ≤ D M).card
    let T := (Nat.smoothNumbersUpTo X (y + 1)).card
    (∀ M > 0,
        C M true ≤ T ∧
          T ≤ C M false ∧
            C M true ≤ C (2 * M) true ∧
              C (2 * M) false ≤ C M false ∧
                (2 ^ h * (2 * X + 1) ^ M < (2 * X + 2) ^ M → C M true = T ∧ C M false = T)) ∧
      (∀ M up,
          C M up =
            ((∑ s ∈ range (D M + 1), (Polynomial.X : ℕ[X]) ^ s) *
                  ∏ i : ↥P,
                    ∑ e : Fin (h + 1),
                      (Polynomial.X : ℕ[X]) ^ (weight M up i.val * e.val)).coeff
              (D M)) ∧
        ∃ k : ℕ, 2 ^ h * (2 * X + 1) ^ (2 ^ k) < (2 * X + 2) ^ (2 ^ k) := by
  refine ⟨fun M H ↦ package X y M XP H, ?_, eventuallyBound X⟩; intro M up; cases up
  · exact coefficient (X := X) (y := y) (M := M) (lower M)
  · exact coefficient (X := X) (y := y) (M := M) (upper M)

end MetaMathlibExt
