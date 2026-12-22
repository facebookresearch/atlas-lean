/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Odd parts of three relative cyclotomic class numbers
-/
namespace OddCyclotomicClassProducts
open Polynomial Finset
private abbrev V :=
  List ℚ

private def deg (a : V) : ℕ :=
  a.length - 1

private def atC (a : V) (i : ℕ) : ℚ :=
  a[i]?.getD 0

private noncomputable def poly (a : V) : ℚ[X] :=
  ofFn (deg a + 1) fun i => atC a i.val

private def valAt (a : V) (x : ℚ) : ℚ :=
  ∑ i : Fin (deg a + 1), atC a i.val * x ^ i.val

private lemma ev (a : V) (x : ℚ) : (poly a).eval x = valAt a x := by
  unfold poly valAt
  rw [ofFn_eq_sum_monomial, ← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom, eval_monomial]

private lemma bd (a : V) : (poly a).natDegree ≤ deg a :=
  Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _)

private lemma cf (a : V) : (poly a).coeff (deg a) = atC a (deg a) :=
  ofFn_coeff_eq_val_of_lt _ (by omega)

private noncomputable def res (a b : V) : ℚ :=
  (poly a).resultant (poly b) (deg a) (deg b)

private def test (a b q r : V) : Prop :=
  deg q + deg b ≤ deg a ∧
    deg r ≤ deg a ∧
      ∀ i : Fin (deg a + 1), valAt a i.val = valAt r i.val + valAt b i.val * valAt q i.val

private instance instCheckedDivision (a b q r : V) : Decidable (test a b q r) := by
  unfold test; infer_instance

private lemma identity {a b q r : V} (h : test a b q r) :
    poly a = poly r + poly b * poly q := by
  apply sub_eq_zero.mp
  apply
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun i : Fin (deg a + 1) =>
      (i.val : ℚ)) (fun i j e => Fin.ext (Nat.cast_injective e))
  · intro i; rw [eval_sub, eval_add, eval_mul, ev, ev, ev, ev, sub_eq_zero]; exact h.2.2 i
  · rw [Fintype.card_fin]
    have z : (poly b * poly q).natDegree ≤ deg a :=
      (natDegree_mul_le ..).trans
        (by have c := h.1; have d := bd b; have e := bd q; omega)
    exact
      Nat.lt_succ_of_le
        ((natDegree_sub_le ..).trans
          (max_le (bd a) ((natDegree_add_le ..).trans (max_le ((bd r).trans h.2.1) z))))

private lemma descent {a b q r : V} (h : test a b q r) :
    res a b = (-1) ^ (deg a * deg b) * atC b (deg b) ^ (deg a - deg r) * res b r := by
  unfold res; rw [resultant_comm]; nth_rw 1 [identity h]
  rw [resultant_add_mul_right _ _ _ _ _ ((Nat.add_le_add_right (bd q) _).trans h.1)
      (bd b)]
  have e : deg a = deg r + (deg a - deg r) := by have v := h.2.1; omega
  conv_lhs => rhs; rw [e, resultant_add_right_deg _ _ _ _ _ (bd r), cf]
  ring

private def cut (a : V) : V :=
  a.reverse.dropWhile (· = 0) |>.reverse

private def divide (a b : V) : V × V :=
  let n := deg b
  let size := deg a - n + 1
  ((List.range size).reverse.foldl
    (fun (u : V × V) j =>
      let c := atC u.2 (j + n) / atC b n
      (c :: u.1,
        (List.range (j + n)).map fun i =>
          atC u.2 i - (if i < j then 0 else c * atC b (i - j))))
    ([], a))

private def go : ℕ → V → V → Option ℚ
  | 0, _, _ => none
  | n + 1, a, b =>
    if deg b = 0 then some ((atC b 0) ^ deg a)
    else
      let qr := divide a b
      let r := cut qr.2
      if test a b qr.1 r then
        (go n b r).map
          (fun z => (-1) ^ (deg a * deg b) * atC b (deg b) ^ (deg a - deg r) * z)
      else none

private lemma sound (n : ℕ) (a b : V) (z : ℚ) (h : go n a b = some z) : res a b = z := by
  induction n generalizing a b z with
  | zero => contradiction
  | succ n ih =>
    unfold go at h; split at h
    · rename_i he
      have eq : poly b = C (atC b 0) := by
        rw [← he, ← cf, he]
        apply eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero ((bd b).trans he.le))
      rw [res, eq, he, resultant_C_right, pow_zero, one_mul]; exact Option.some.inj h
    · dsimp only at h; split at h
      · rename_i yes
        cases e : go n b (cut (divide a b).2) with
        | none => rw [e] at h; contradiction
        | some u => rw [e] at h; rw [descent yes, ih _ _ _ e]; exact Option.some.inj h
      · contradiction

private def phi : ℕ → V
  | 1 => [-1, 1]
  | 2 => [1, 1]
  | 3 => [1, 1, 1]
  | 5 => [1, 1, 1, 1, 1]
  | 6 => [1, -1, 1]
  | 7 => [1, 1, 1, 1, 1, 1, 1]
  | 10 => [1, -1, 1, -1, 1]
  | 13 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 14 => [1, -1, 1, -1, 1, -1, 1]
  | 23 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 26 => [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1]
  | 35 =>
    [1, -1, 0, 0, 0, 1, -1, 1, -1, 0, 1, -1, 1, -1, 1, 0, -1, 1, -1, 1, 0, 0, 0, -1, 1]
  | 39 =>
    [1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1]
  | 46 => [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1]
  | 70 =>
    [1, 1, 0, 0, 0, -1, -1, -1, -1, 0, 1, 1, 1, 1, 1, 0, -1, -1, -1, -1, 0, 0, 0, 1, 1]
  | 78 =>
    [1, 1, 0, -1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 0, -1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1]
  | _ => []

private def f (p g : ℕ) : V :=
  (List.range ((p - 1) / 2)).map fun i => 2 * (g ^ i % p : ℕ) - (p : ℚ)

private def relevant (n : ℕ) : Prop :=
  n ∣ 46 ∨ n ∣ 70 ∨ n ∣ 78

private instance instRelevantDecidable (n : ℕ) : Decidable (relevant n) := by
  unfold relevant; infer_instance

private lemma facts (n : ℕ) (h : relevant n) :
    0 < n ∧
      n < 79 ∧
        ∑ d ∈ n.divisors, deg (phi d) ≤ n ∧
          ∀ i : Fin (n + 1),
            (∏ d ∈ n.divisors, valAt (phi d) i.val) = (i.val : ℚ) ^ n - 1 := by
  have k : 0 < n ∧ n < 79 := by
    rcases h with h | h | h <;> have b := Nat.le_of_dvd (by decide) h <;>
        have a := Nat.pos_of_dvd_of_pos h (by decide) <;>
      omega
  refine ⟨k.1, k.2, ?_⟩
  exact
    (by decide +kernel :
        ∀ n : Fin 79,
          relevant n.val →
            (∑ d ∈ n.val.divisors, deg (phi d)) ≤ n.val ∧
              ∀ i : Fin (n.val + 1),
                (∏ d ∈ n.val.divisors, valAt (phi d) i.val) = (i.val : ℚ) ^ n.val - 1)
      ⟨n, k.2⟩ h

private lemma phiEq (n : ℕ) (h : relevant n) : poly (phi n) = cyclotomic n ℚ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨pos, _, hd, he⟩ := facts n h
    have ident : (∏ d ∈ n.divisors, poly (phi d)) = (X : ℚ[X]) ^ n - 1 := by
      apply sub_eq_zero.mp
      apply
        eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun i : Fin (n + 1) =>
          (i.val : ℚ)) (fun i j e => Fin.ext (Nat.cast_injective e))
      · intro i; rw [eval_sub, eval_sub, eval_X_pow, eval_one, eval_prod, sub_eq_zero]
        simp_rw [ev]; exact he i
      · rw [Fintype.card_fin]; apply Nat.lt_succ_of_le; apply (natDegree_sub_le ..).trans
        apply max_le
        · exact (natDegree_prod_le ..).trans ((sum_le_sum fun i _ => bd _).trans hd)
        · exact (natDegree_sub_le ..).trans (by simp)
    rw [← prod_cyclotomic_eq_X_pow_sub_one pos, ← Nat.cons_self_properDivisors pos.ne',
      prod_cons, prod_cons] at ident
    have e : ∀ d ∈ n.properDivisors, poly (phi d) = cyclotomic d ℚ := by
      intro d hd
      obtain ⟨u, v⟩ := Nat.mem_properDivisors.mp hd; apply ih d v
      exact
        h.imp (fun h => u.trans h)
          (fun h => h.imp (fun h => u.trans h) (fun h => u.trans h))
    rw [prod_congr rfl e] at ident
    exact mul_right_cancel₀ (prod_ne_zero_iff.mpr fun i _ => cyclotomic_ne_zero i ℚ) ident

private def ps : Fin 3 → ℕ :=
  ![47, 71, 79]

private def gs : Fin 3 → ℕ :=
  ![5, 7, 3]

private def ords (p : ℕ) : Finset ℕ :=
  (p - 1).divisors.filter fun d => ¬d ∣ (p - 1) / 2

private def factorQ (i : Fin 3) (d : ℕ) : ℚ :=
  if i = 0 then (if d = 2 then -5 else 583008256 / 47)
  else
    if i = 1 then
      (if d = 2 then -7
      else if d = 10 then 16 else if d = 14 then 448 else 1329443373056 / 71)
    else
      (if d = 2 then -5
      else if d = 6 then 4 else if d = 26 then 217088 else 6340294475776 / 79)

private def calcNorm (i : Fin 3) (d : ℕ) : Option ℚ :=
  (go 45 (f (ps i) (gs i)) (phi d)).map fun u =>
    (-1) ^ (deg (phi d) * deg (f (ps i) (gs i))) * u / (ps i : ℚ) ^ deg (phi d)

private noncomputable def normQ (i : Fin 3) (d : ℕ) : ℚ :=
  (cyclotomic d ℚ).resultant (poly (f (ps i) (gs i))) d.totient ((ps i - 1) / 2 - 1) /
    (ps i : ℚ) ^ d.totient

private def goodFactor (i : Fin 3) (d : ℕ) : Prop :=
  calcNorm i d = some (factorQ i d) ∧
    relevant d ∧ deg (phi d) = d.totient ∧ deg (f (ps i) (gs i)) = (ps i - 1) / 2 - 1

private instance instGoodFactorDecidable (i : Fin 3) (d : ℕ) :
    Decidable (goodFactor i d) := by unfold goodFactor; infer_instance

private lemma factor0x2 : goodFactor 0 2 := by decide +kernel

private lemma factor0x46 : goodFactor 0 46 := by decide +kernel

private lemma factor1x2 : goodFactor 1 2 := by decide +kernel

private lemma factor1x10 : goodFactor 1 10 := by decide +kernel

private lemma factor1x14 : goodFactor 1 14 := by decide +kernel

private lemma factor1x70 : goodFactor 1 70 := by decide +kernel

private lemma factor2x2 : goodFactor 2 2 := by decide +kernel

private lemma factor2x6 : goodFactor 2 6 := by decide +kernel

private lemma factor2x26 : goodFactor 2 26 := by decide +kernel

private lemma factor2x78 : goodFactor 2 78 := by decide +kernel

private lemma pass (i : Fin 3) (d : ℕ) (h : d ∈ ords (ps i)) : goodFactor i d := by
  fin_cases i
  · have a : d ∈ ({ 2, 46 } : Finset ℕ) := by
      rw [← (by decide +kernel : ords (ps 0) = { 2, 46 })]; exact h
    simp only [mem_insert, mem_singleton] at a; rcases a with rfl | rfl
    · exact factor0x2
    · exact factor0x46
  · have a : d ∈ ({ 2, 10, 14, 70 } : Finset ℕ) := by
      rw [← (by decide +kernel : ords (ps 1) = { 2, 10, 14, 70 })]; exact h
    simp only [mem_insert, mem_singleton] at a; rcases a with rfl | rfl | rfl | rfl
    · exact factor1x2
    · exact factor1x10
    · exact factor1x14
    · exact factor1x70
  · have a : d ∈ ({ 2, 6, 26, 78 } : Finset ℕ) := by
      rw [← (by decide +kernel : ords (ps 2) = { 2, 6, 26, 78 })]; exact h
    simp only [mem_insert, mem_singleton] at a; rcases a with rfl | rfl | rfl | rfl
    · exact factor2x2
    · exact factor2x6
    · exact factor2x26
    · exact factor2x78

private lemma normFact (i : Fin 3) {d : ℕ} (h : d ∈ ords (ps i)) :
    normQ i d = factorQ i d := by
  have check := pass i d h
  obtain ⟨c, y, l, m⟩ := check; unfold calcNorm at c
  cases e : go 45 (f (ps i) (gs i)) (phi d) with
  | none => rw [e] at c; contradiction
  | some u =>
    rw [e] at c; rw [normQ, ← phiEq d y, ← l, ← m, resultant_comm]
    change (-1 : ℚ) ^ _ * res _ _ / _ = _; rw [sound _ _ _ _ e]; exact Option.some.inj c

private noncomputable def signedProduct (i : Fin 3) : ℚ :=
  ps i * ∏ d ∈ ords (ps i), normQ i d

private def oddH : Fin 3 → ℕ :=
  ![695, 3882809, 100146415]

private def twos : Fin 3 → ℕ :=
  ![22, 34, 38]

private lemma total (i : Fin 3) : signedProduct i = -(2 ^ (twos i) * (oddH i : ℚ)) := by
  rw [signedProduct, prod_congr rfl (fun d h => normFact i h)]
  fin_cases i <;> decide +kernel

private lemma cancelTwo (a b x y : ℕ) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (eq : 2 ^ a * x = 2 ^ b * y) : x = y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using eq
    | succ b =>
      simp only [pow_zero, one_mul, pow_succ'] at eq; rw [mul_assoc] at eq
      omega
  | succ a ih =>
    cases b with
    | zero => simp only [pow_zero, one_mul, pow_succ'] at eq; rw [mul_assoc] at eq; omega
    | succ b =>
      simp only [pow_succ' (2 : ℕ), mul_assoc,
        Nat.mul_right_inj (by decide : (2 : ℕ) ≠ 0)] at eq
      exact ih b eq

private lemma odds (i : Fin 3) (H : ℕ) (h : H % 2 = 1) (a b : ℕ)
    (comp : (H : ℚ) * 2 ^ a = -signedProduct i * 2 ^ b) : H = oddH i := by
  have e : (2 : ℚ) ^ a * H = 2 ^ (twos i + b) * oddH i := by
    rw [total] at comp
    rw [pow_add]; linear_combination comp
  exact
    cancelTwo a _ H _ h ((by decide +kernel : ∀ i, oddH i % 2 = 1) i)
      (by exact_mod_cast e)

/--
**Odd relative class numbers at conductors forty-seven, seventy-one and seventy-nine.**
For $p=47,71,79$, the odd parts of $h^-=h(\mathbf Q(\zeta_p))/h(\mathbf Q(\zeta_p)^+)$
are respectively $695$, $3882809$ and $100146415$. No power of two is determined.
The input is the relative class number formula up to sign and powers of two:
$h^-$ agrees with $p\prod_{\chi\text{ odd}}B_{1,\chi}$ up to such a factor,
where $B_{1,\chi}=p^{-1}\sum_{a=1}^{p-1}a\chi(a)$.

Choose the primitive root $g=5,7,3$, respectively, and put $m=(p-1)/2$ and
$f(X)=\sum_{0\le j<m}(2(g^j\bmod p)-p)X^j$. For odd characters
$\chi(-1)=-1$; combining the terms with exponents $j$ and $j+m$ gives
$pB_{1,\chi}=f(\chi(g))$. The contribution of exact character order $d$ is
$\operatorname{Res}(\Phi_d,f)/p^{\varphi(d)}$ for $d\mid2m$, $d\nmid m$.
Here $\Phi_d$ is the cyclotomic polynomial, whose roots are the primitive
$d$th roots of unity. This expresses the arithmetic input as a finite product.

At $47$ the positive odd contributions at orders $2,46$ are $5,139/47$.
At $71$ the orders $2,10,14,70$ give $7,1,7,79241/71$. At $79$ the orders
$2,6,26,78$ give $5,1,53,377911/79$. In these contributions the sign and
all factors of two are removed from numerator and denominator.

Source: R. T. Sharifi, [Modular curves and cyclotomic fields](https://swc-math.github.io/aws/2018/2018SharifiNotes.pdf#page=11),
Example 2.1.15 and Theorem 2.1.20, p. 11. The generalized Bernoulli sum and
class number formula are inputs; the three finite products are computed here. -/
public theorem odd_relative_class_numbers_at_forty_seven_seventy_one_and_seventy_nine :
    let P : Fin 3 → ℕ := ![47, 71, 79]
    let G : Fin 3 → ℕ := ![5, 7, 3]
    let V (i : Fin 3) : ℚ[X] :=
      ofFn ((P i - 1) / 2) (fun j => 2 * ((G i) ^ j.val % (P i) : ℕ) - (P i : ℚ))
    let S (i : Fin 3) := ((P i - 1).divisors.filter fun d => ¬d ∣ (P i - 1) / 2)
    let Q (i : Fin 3) (d : ℕ) : ℚ :=
      (cyclotomic d ℚ).resultant (V i) d.totient ((P i - 1) / 2 - 1) /
        (P i : ℚ) ^ d.totient
    (∀ i : Fin 3,
        (P i).Prime ∧
          ((range (P i - 1)).image fun j => (G i) ^ j % (P i)) = Icc 1 (P i - 1) ∧
            G i ^ ((P i - 1) / 2) % P i = P i - 1) ∧
      (∀ i : Fin 3,
          ∀ d ∈ S i,
            Q i d =
              (if i = 0 then (if d = 2 then -5 else 583008256 / 47)
              else
                if i = 1 then
                  (if d = 2 then -7
                  else if d = 10 then 16 else if d = 14 then 448 else 1329443373056 / 71)
                else
                  (if d = 2 then -5
                  else
                    if d = 6 then 4
                    else if d = 26 then 217088 else 6340294475776 / 79))) ∧
        (∀ i : Fin 3,
          ∀ H : ℕ,
            H % 2 = 1 →
              ∀ a b : ℕ,
                (H : ℚ) * 2 ^ a = -(P i : ℚ) * (∏ d ∈ S i, Q i d) * 2 ^ b →
                  H = ![695, 3882809, 100146415] i) := by
  intro P G V S Q
  have pol (i : Fin 3) : V i = poly (f (ps i) (gs i)) := by
    have m : deg (f (ps i) (gs i)) + 1 = (P i - 1) / 2 := by
      change deg (f (ps i) (gs i)) + 1 = (ps i - 1) / 2
      exact
        (by decide +kernel : ∀ i : Fin 3, deg (f (ps i) (gs i)) + 1 = (ps i - 1) / 2) i
    ext j; by_cases hj : j < (P i - 1) / 2
    · change (ofFn _ _).coeff _ = (ofFn _ _).coeff _
      rw [ofFn_coeff_eq_val_of_lt _ hj, ofFn_coeff_eq_val_of_lt _ (m.symm ▸ hj)]
      simp [atC, f, hj, P, G, ps, gs]
    · change (ofFn _ _).coeff _ = (ofFn _ _).coeff _
      rw [ofFn_coeff_eq_zero_of_ge _ (by omega), ofFn_coeff_eq_zero_of_ge _ (by omega)]
  have eq (t : Fin 3) (d : ℕ) : Q t d = normQ t d := by dsimp only [Q]; rw [pol]; rfl
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i d h; rw [eq]; exact normFact i h
  · intro i H h a b e; simp_rw [eq] at e; apply odds i H h a b
    change (H : ℚ) * 2 ^ a = -((P i : ℚ) * (∏ d ∈ S i, normQ i d)) * 2 ^ b
    rw [← neg_mul]; exact e


end OddCyclotomicClassProducts
