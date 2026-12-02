/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.ZMod.Basic
public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum
import MathlibExt.NumberTheory.QuadraticResidueWeightedZeroSumConstants
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Three-term sums with unit-square weights

For a prime $p \ge 7$ and any natural exponent $r$, three unit coefficients in
$\mathbb{Z}/p^r\mathbb{Z}$ suffice to represent every residue with unit-square weights.
For $r=0$ the ring is trivial. For $r>0$, apply Cauchy–Davenport twice modulo $p$;
then correct one summand by a square in the kernel of reduction on units.
For $r>0$ with the same hypotheses on the prime and the coefficients, the weights may
instead be independently prescribed to be square units or nonsquare units. Lift a
nonsquare from the prime field and absorb it into the coefficients at the nonsquare
positions before applying the square-weight theorem.
Consequently, a sequence with at least three unit entries has a square-weighted zero sum
modulo $p^r$ for every prime $p \ge 7$ and natural $r$: assign weight $1$ to the remaining
entries and choose the three square weights to cancel their sum. This includes $r=0$,
when the ring is trivial. For any odd prime $p$ and $r>0$, three unit coefficients also
suffice if the last two summands may be zero: solve for their square weights modulo $p$,
then absorb the error of the lift into the first, mandatory unit-square weight.

## References

* Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to the Jacobi
  Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7, pp. 1–17,
  Lemmas 17 and 18 and Corollary 19 (p. 6).
* Kenneth Ireland and Michael Rosen, *A Classical Introduction to Modern Number Theory*,
  2nd ed., Springer, 1992, Theorem 2 (p. 43). The paper uses cyclicity of the units of an
  odd prime power from this theorem; here only a nonsquare in the prime field is needed.
* M. N. Chintamani and B. K. Moriya, *Generalizations of some zero sum theorems*, Proceedings
  of the Indian Academy of Sciences (Mathematical Sciences) 122 (2012), pp. 15–21, Lemma 1
  (the original result cited by Mondal, Paul and Paul).
* Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
  Sequences 27 (2024), Article 24.6.6, pp. 1–16, Lemma 27 (p. 11).
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Paul2/paul2.pdf
* Sukumar Das Adhikari, Chantal David and Jorge Jiménez Urroz, *Generalizations of some zero-sum
  theorems*, INTEGERS 8 (2008), Article A52, Theorem 7 and its proof, cited by Paul and Paul
  for Lemma 27.
* The two optional weights use `exists_scaled_squares_add_eq` from
  `MathlibExt.NumberTheory.QuadraticResidueWeightedZeroSumConstants`; the remaining weight
  uses the same principal-unit lift as `unit_square_three_sumset_eq_univ`.
-/

namespace MetaMathlibExt

open scoped Pointwise

set_option quotPrecheck false in
/-- `U(n)²`, the squares of units of `ℤ_n`. -/
local notation "unitSqSet" n:max => {x : ZMod n | ∃ y : ZMod n, IsUnit y ∧ y ^ 2 = x}

-- Over the prime field, each dilate of the nonzero squares contains at least `(p - 1) / 2` terms.
private theorem exists_three_nonzero_square_weights {p : ℕ} [Fact p.Prime] (h7 : 7 ≤ p)
    (x : Fin 3 → ZMod p) (hx : ∀ i, x i ≠ 0) (z : ZMod p) :
    ∃ u : Fin 3 → ZMod p, (∀ i, u i ≠ 0) ∧ ∑ i, u i ^ 2 * x i = z := by
  let T : Finset (ZMod p) := Finset.univ.erase 0
  let S := T.image (· ^ 2)
  have hfull : (Finset.univ.image (fun y : ZMod p => y ^ 2)) = insert 0 S := by
    calc
      _ = (insert 0 T).image (· ^ 2) := by rw [Finset.insert_erase (Finset.mem_univ _)]
      _ = _ := by simp [Finset.image_insert, S]
  have hp' : p ≤ 2 * (S.card + 1) := by
    have h := FiniteField.card_image_polynomial_eval
      (p := (Polynomial.X : Polynomial (ZMod p)) ^ 2) (by simp)
    simp only [Polynomial.natDegree_X_pow, Polynomial.eval_pow, Polynomial.eval_X, ZMod.card,
      hfull] at h
    exact h.trans (Nat.mul_le_mul_left _ (Finset.card_insert_le _ _))
  let A (i : Fin 3) := S.image (· * x i)
  have hcard (i : Fin 3) : (A i).card = S.card :=
    Finset.card_image_of_injective _ (mul_left_injective₀ (hx i))
  have hne (i : Fin 3) : (A i).Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  have h01 := ZMod.cauchy_davenport (Fact.out : p.Prime) (hne 0) (hne 1)
  have h012 := ZMod.cauchy_davenport (Fact.out : p.Prime) ((hne 0).add (hne 1)) (hne 2)
  have hcover : A 0 + A 1 + A 2 = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hle := Finset.card_le_univ (A 0 + A 1 + A 2)
    rw [ZMod.card] at hle ⊢
    simp only [hcard, min_le_iff] at h01 h012
    obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    exact le_antisymm hle (by omega)
  have hz : z ∈ A 0 + A 1 + A 2 := hcover ▸ Finset.mem_univ z
  obtain ⟨b, hb, b₂, hb₂, rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨b₀, hb₀, b₁, hb₁, rfl⟩ := Finset.mem_add.mp hb
  have root (i : Fin 3) (b : ZMod p) (hb : b ∈ A i) : ∃ u ≠ 0, u ^ 2 * x i = b := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨u, (Finset.mem_erase.mp hu).1, rfl⟩
  obtain ⟨u₀, hu₀, rfl⟩ := root 0 b₀ hb₀
  obtain ⟨u₁, hu₁, rfl⟩ := root 1 b₁ hb₁
  obtain ⟨u₂, hu₂, rfl⟩ := root 2 b₂ hb₂
  refine ⟨![u₀, u₁, u₂], ?_, ?_⟩
  · intro i
    fin_cases i <;> assumption
  · simp [Fin.sum_univ_three]

-- A principal unit modulo an odd prime power has odd order, so it has a unit square root.
private theorem exists_unit_sq_of_reduction_one {p r : ℕ} (hp : p.Prime) (hpodd : Odd p)
    (hpr : p ∣ p ^ r) (y : ZMod (p ^ r)) (hy : ZMod.castHom hpr (ZMod p) y = 1) :
    ∃ u : ZMod (p ^ r), IsUnit u ∧ u ^ 2 = y := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hyval : (y.val : ZMod p) = 1 := by
    simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using hy
  have hmod := (ZMod.natCast_eq_natCast_iff' y.val 1 p).mp
    (by simpa only [Nat.cast_one] using hyval)
  have hyrep : y.val = 1 + p * (y.val / p) := by
    rw [Nat.mod_eq_of_lt hp.one_lt] at hmod
    simpa only [hmod] using (Nat.mod_add_div y.val p).symm
  have hpow : y ^ (p ^ r) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (pow_pow_modEq_one p r (y.val / p))
    simpa only [← hyrep, Nat.cast_pow, ZMod.natCast_zmod_val, Nat.cast_one] using h
  have hyunit : IsUnit y := (isUnit_pow_iff (pow_ne_zero _ hp.ne_zero)).mp (hpow ▸ isUnit_one)
  obtain ⟨k, hk⟩ := hpodd.pow (n := r)
  refine ⟨y ^ (k + 1), hyunit.pow _, ?_⟩
  rw [← pow_mul, show (k + 1) * 2 = p ^ r + 1 by omega, pow_succ, hpow, one_mul]

/-- **Three-term sums of square-weighted units cover $\mathbb{Z}_{p^r}$.** Let $p \ge 7$ be a
prime, $r$ a natural number and $n = p^r$; write $\mathbb{Z}_n = \mathbb{Z}/n\mathbb{Z}$ and
$A = U(n)^2$ for the set of squares of units of $\mathbb{Z}_n$. For all units $x_1, x_2, x_3$ of
$\mathbb{Z}_n$, $A x_1 + A x_2 + A x_3 = \mathbb{Z}_n$: every $z \in \mathbb{Z}_n$ equals
$a_1 x_1 + a_2 x_2 + a_3 x_3$ for some $a_1, a_2, a_3 \in A$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7, Lemma 17
(`jis-2024-24.1.7-lem-17`). -/
public theorem unit_square_three_sumset_eq_univ (p r : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (x : Fin 3 → ZMod (p ^ r)) (hx : ∀ i, IsUnit (x i)) (z : ZMod (p ^ r)) :
    ∃ a : Fin 3 → ZMod (p ^ r), (∀ i, a i ∈ unitSqSet (p ^ r)) ∧ ∑ i, a i * x i = z := by
  obtain rfl | hr := Nat.eq_zero_or_pos r
  · have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact ⟨fun _ => 1, fun _ => ⟨1, isUnit_one, one_pow _⟩, Subsingleton.elim _ _⟩
  have : Fact p.Prime := ⟨hp⟩
  have hpr : p ∣ p ^ r := dvd_pow_self _ hr.ne'
  let ρ := ZMod.castHom hpr (ZMod p)
  obtain ⟨v, hv, hz⟩ := exists_three_nonzero_square_weights h7 (fun i => ρ (x i))
    (fun i => ((hx i).map ρ).ne_zero) (ρ z)
  let u (i : Fin 3) : ZMod (p ^ r) := (v i).val
  have hρ (i : Fin 3) : ρ (u i) = v i := by simp [u, ρ]
  have hu (i : Fin 3) : IsUnit (u i) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mpr fun hd =>
      hv i ((ZMod.natCast_zmod_val (v i)).symm ▸ (ZMod.natCast_eq_zero_iff _ _).mpr hd)
  -- The desired first summand and its provisional value have the same reduction.
  obtain ⟨c, hc⟩ := (hu 0).pow 2 |>.mul (hx 0)
  let b := z - (u 1 ^ 2 * x 1 + u 2 ^ 2 * x 2)
  let y := b * (↑c⁻¹ : ZMod (p ^ r))
  have hy : y * (c : ZMod (p ^ r)) = b := by simp [y, mul_assoc]
  have hbc : ρ b = ρ c := by
    simp only [Fin.sum_univ_three] at hz
    simp only [b, hc, map_sub, map_add, map_mul, map_pow, hρ]
    rw [← hz, add_assoc, add_sub_cancel_right]
  have hyρ : ρ y = 1 := by
    apply mul_right_cancel₀ (c.isUnit.map ρ).ne_zero
    rw [one_mul, ← map_mul, hy, hbc]
  obtain ⟨t, ht, hty⟩ := exists_unit_sq_of_reduction_one hp (hp.odd_of_ne_two (by omega)) hpr y hyρ
  let w : Fin 3 → ZMod (p ^ r) := ![t * u 0, u 1, u 2]
  refine ⟨fun i => w i ^ 2, ?_, ?_⟩
  · refine fun i => ⟨w i, ?_, rfl⟩
    fin_cases i
    · exact ht.mul (hu 0)
    · exact hu 1
    · exact hu 2
  · rw [Fin.sum_univ_three]
    change (t * u 0) ^ 2 * x 0 + u 1 ^ 2 * x 1 + u 2 ^ 2 * x 2 = z
    rw [mul_pow, hty, mul_assoc, ← hc, hy, add_assoc]
    exact sub_add_cancel _ _

/-- **Three-term sums with prescribed square classes cover $\mathbb{Z}_{p^r}$.** Let $p \ge 7$ be
a prime, $r \ge 1$ and $n = p^r$; write $\mathbb{Z}_n = \mathbb{Z}/n\mathbb{Z}$, $U(n)$ for its
group of units, $A_1 = U(n)^2$ for the set of squares of units and $A_2 = U(n) \setminus U(n)^2$.
For all units $x_1, x_2, x_3$ of $\mathbb{Z}_n$ and every $f : \{1, 2, 3\} \to \{1, 2\}$,
$A_{f(1)} x_1 + A_{f(2)} x_2 + A_{f(3)} x_3 = \mathbb{Z}_n$: every $z \in \mathbb{Z}_n$ equals
$a_1 x_1 + a_2 x_2 + a_3 x_3$ for some $a_1 \in A_{f(1)}$, $a_2 \in A_{f(2)}$, $a_3 \in A_{f(3)}$.

The hypothesis $r \ge 1$ is needed: for $r = 0$, $\mathbb{Z}_1 = \{0\}$ has $0 = 0^2$ as its only
unit, so $A_2$ is empty.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7, Lemma 18
(`jis-2024-24.1.7-lem-18`). -/
public theorem unit_square_class_three_sumset_eq_univ (p r : ℕ) (hp : p.Prime)
    (h7 : 7 ≤ p) (hr : 0 < r) (x : Fin 3 → ZMod (p ^ r)) (hx : ∀ i, IsUnit (x i))
    (f : Fin 3 → Bool) (z : ZMod (p ^ r)) :
    ∃ a : Fin 3 → ZMod (p ^ r),
      (∀ i, IsUnit (a i) ∧ (a i ∈ unitSqSet (p ^ r) ↔ f i = true)) ∧ ∑ i, a i * x i = z := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    ((ZMod.ringChar_zmod_n p).trans_ne (by omega))
  have hg₀ : g ≠ 0 := fun h => hg (h.symm ▸ IsSquare.zero)
  let c : ZMod (p ^ r) := g.val
  have hcu : IsUnit c := (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mpr fun hd =>
    hg₀ ((ZMod.natCast_zmod_val g).symm ▸ (ZMod.natCast_eq_zero_iff _ _).mpr hd)
  let ρ := ZMod.castHom (dvd_pow_self p hr.ne') (ZMod p)
  have hρ : ρ c = g := by simp [ρ, c]
  have hnc : ¬ IsSquare c := fun hc => hg (hρ ▸ hc.map ρ)
  let w (i : Fin 3) : ZMod (p ^ r) := if f i then 1 else c
  have hw (i : Fin 3) : IsUnit (w i) := by
    cases hfi : f i with
    | false => simpa [w, hfi] using hcu
    | true => simp [w, hfi]
  obtain ⟨b, hb, hsum⟩ := unit_square_three_sumset_eq_univ p r hp h7
    (fun i => w i * x i) (fun i => (hw i).mul (hx i)) z
  refine ⟨fun i => w i * b i, fun i => ?_, ?_⟩
  · obtain ⟨v, hv, hv₂⟩ := hb i
    refine ⟨(hw i).mul (hv₂ ▸ hv.pow 2), ?_⟩
    cases hfi : f i with
    | true => simpa [w, hfi] using hb i
    | false =>
      simp only [w, hfi, Bool.false_eq_true, ↓reduceIte, iff_false]
      rintro ⟨u, -, hu₂⟩
      obtain ⟨e, he⟩ := hv
      have hcancel : (c * b i) * (↑e⁻¹ : ZMod (p ^ r)) ^ 2 = c := by
        rw [← hv₂, ← he, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
      exact hnc (hcancel ▸ (hu₂ ▸ IsSquare.sq u).mul (IsSquare.sq _))
  · calc
      ∑ i, (w i * b i) * x i = ∑ i, b i * (w i * x i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_comm (w i) (b i), mul_assoc]
      _ = z := hsum

set_option quotPrecheck false in
/-- `x : Fin k → ZMod n` is an `A`-weighted zero-sum sequence. -/
local notation "IsWeightedZeroSum" n:max k:max A:max x:max =>
  ∃ a : Fin k → ZMod n, (∀ i, a i ∈ A) ∧ ∑ i, a i * x i = 0

open Classical in
/-- **Three unit terms force a square-weighted zero sum modulo $p^r$.** Let $p \ge 7$ be a prime,
$r$ a natural number and $n = p^r$, and let $U(n)^2$ be the set of squares of units of
$\mathbb{Z}_n = \mathbb{Z}/n\mathbb{Z}$. If a sequence $(x_1, \dots, x_k)$ in $\mathbb{Z}_n$ has
at least three indices $i$ with $x_i$ a unit, then there are $a_1, \dots, a_k \in U(n)^2$ with
$a_1 x_1 + \dots + a_k x_k = 0$, that is, the sequence is a $U(n)^2$-weighted zero-sum sequence.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7,
Corollary 19 (`jis-2024-24.1.7-cor-19`). -/
public theorem unit_square_weighted_zero_sum_prime_power (p r k : ℕ) (hp : p.Prime)
    (h7 : 7 ≤ p) (x : Fin k → ZMod (p ^ r))
    (h : 3 ≤ (Finset.univ.filter fun i => IsUnit (x i)).card) :
    IsWeightedZeroSum (p ^ r) k (unitSqSet (p ^ r)) x := by
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 3)
    (by simpa only [Fintype.card_fin] using h)
  let s := Finset.univ.map e
  obtain ⟨a, ha, hsum⟩ := unit_square_three_sumset_eq_univ p r hp h7 (fun j => x (e j))
    (fun j => (Finset.mem_filter.mp (he ⟨j, rfl⟩)).2) (-∑ i ∈ Finset.univ \ s, x i)
  let w := Function.extend e a (fun _ => 1)
  have hw (j : Fin 3) : w (e j) = a j := e.injective.extend_apply a _ j
  have hw_rest (i : Fin k) (hi : i ∉ s) : w i = 1 :=
    Function.extend_apply' a _ i (fun ⟨j, hj⟩ => hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩))
  refine ⟨w, fun i => ?_, ?_⟩
  · by_cases hi : i ∈ s
    · obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
      rw [hw]
      exact ha j
    · rw [hw_rest i hi]
      exact ⟨1, isUnit_one, one_pow _⟩
  · rw [← Finset.sum_sdiff (Finset.subset_univ s)]
    have hrest : ∑ i ∈ Finset.univ \ s, w i * x i = ∑ i ∈ Finset.univ \ s, x i :=
      Finset.sum_congr rfl fun i hi => by rw [hw_rest i (Finset.mem_sdiff.mp hi).2, one_mul]
    rw [hrest, Finset.sum_map]
    simp only [hw, hsum, add_neg_cancel]

/-- **Three unit-square cosets sum to every residue modulo an odd prime power.** Let $p$ be an
odd prime, let $r \ge 1$, and let $A = U(p^r)^2$ be the set of squares of units of
$\mathbb{Z}/p^r\mathbb{Z}$; for $y \in \mathbb{Z}/p^r\mathbb{Z}$ write $Ay = \{ay : a \in A\}$.
For all units $y_1, y_2, y_3$ of $\mathbb{Z}/p^r\mathbb{Z}$, every element of
$\mathbb{Z}/p^r\mathbb{Z}$ is a sum $x_1 + x_2 + x_3$ with $x_1 \in Ay_1$,
$x_2 \in Ay_2 \cup \{0\}$ and $x_3 \in Ay_3 \cup \{0\}$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Lemma 27. -/
public theorem three_unitSquare_cosets_cover (p r : ℕ) (hp : p.Prime)
    (hpOdd : Odd p) (hr : 0 < r) (y₁ y₂ y₃ : ZMod (p ^ r))
    (hy₁ : IsUnit y₁) (hy₂ : IsUnit y₂) (hy₃ : IsUnit y₃) :
    unitSquareSet (p ^ r) * {y₁} +
      (unitSquareSet (p ^ r) * {y₂} ∪ {0} + (unitSquareSet (p ^ r) * {y₃} ∪ {0})) =
        Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hpr : p ∣ p ^ r := dvd_pow_self p hr.ne'
  let ρ := ZMod.castHom hpr (ZMod p)
  have hp₂ : p ≠ 2 := fun h => (by decide : ¬ Odd 2) (h ▸ hpOdd)
  obtain ⟨u, v, huv⟩ := exists_scaled_squares_add_eq hp hp₂
    ((hy₂.map ρ).ne_zero) ((hy₃.map ρ).ne_zero) (ρ z - ρ y₁)
  let lift (t : ZMod p) : ZMod (p ^ r) := t.val
  have hρ (t : ZMod p) : ρ (lift t) = t := by simp [ρ, lift]
  have mem_optional (t : ZMod p) (y : ZMod (p ^ r)) :
      lift t ^ 2 * y ∈ unitSquareSet (p ^ r) * {y} ∪ {0} := by
    by_cases ht : t = 0
    · exact Or.inr (by simp [ht, lift])
    · have hunit : IsUnit (lift t) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mpr fun hd =>
        ht ((ZMod.natCast_zmod_val t).symm ▸ (ZMod.natCast_eq_zero_iff _ _).mpr hd)
      exact Or.inl (Set.mul_mem_mul (mem_unitSquareSet_iff.mpr ⟨lift t, hunit, rfl⟩) (by simp))
  let b := z - (lift u ^ 2 * y₂ + lift v ^ 2 * y₃)
  obtain ⟨c, hc⟩ := hy₁
  let d := b * (↑c⁻¹ : ZMod (p ^ r))
  have hd : d * y₁ = b := by rw [← hc]; simp [d, mul_assoc]
  have hb : ρ b = ρ y₁ := by
    simp only [b, map_sub, map_add, map_mul, map_pow, hρ, huv, sub_sub_cancel]
  have hdρ : ρ d = 1 := by
    apply mul_right_cancel₀ ((hc ▸ c.isUnit).map ρ).ne_zero
    rw [one_mul, ← map_mul, hd, hb]
  obtain ⟨w, hw, hw₂⟩ := exists_unit_sq_of_reduction_one hp hpOdd hpr d hdρ
  refine Set.mem_add.mpr ⟨w ^ 2 * y₁, ?_, _, Set.mem_add.mpr
    ⟨_, mem_optional u y₂, _, mem_optional v y₃, rfl⟩, ?_⟩
  · exact Set.mul_mem_mul (mem_unitSquareSet_iff.mpr ⟨w, hw, rfl⟩) (by simp)
  · rw [hw₂, hd, sub_add_cancel]

end MetaMathlibExt
