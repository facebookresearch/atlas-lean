/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Nat.Sqrt
import Mathlib

/-! # Primitive Fourier coefficients of the six-square theta series -/

namespace MetaMathlibExt
open ArithmeticFunction Finset Polynomial
private abbrev AF :=
  ArithmeticFunction ℤ

private def sign (n : ℕ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

private def chi : AF :=
  ⟨sign, rfl⟩

private theorem signMul (a b : ℕ) : sign (a * b) = sign a * sign b := by
  have e : ∀ x y : Fin 4, sign (x.val * y.val) = sign x.val * sign y.val := by decide +kernel
  have h := e ⟨a % 4, by omega⟩ ⟨b % 4, by omega⟩; simp only [sign, Nat.mod_mod] at h ⊢;
  rw [Nat.mul_mod]; exact h

private theorem chiMult : chi.IsMultiplicative :=
  ⟨rfl, fun {a b} _ ↦ signMul a b⟩

private theorem signPow (p k : ℕ) : chi (p ^ k) = (chi p) ^ k := by
  induction k with
  | zero => simp only [pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, show chi (p ^ k * p) = chi (p ^ k) * chi p from signMul _ _, ih]

private def sq : AF :=
  ⟨fun n ↦ (n : ℤ) ^ 2, by simp⟩

private theorem sqMult : sq.IsMultiplicative :=
  ⟨by rfl, fun {a b} _ ↦ by change ((a * b : ℕ) : ℤ) ^ 2 = _; push_cast; exact mul_pow _ _ _⟩

private def zetaI : AF :=
  (zeta : ArithmeticFunction ℕ)

private def F :=
  sq * chi

private def G :=
  (sq.pmul chi) * zetaI

private theorem fm : F.IsMultiplicative :=
  sqMult.mul chiMult

private theorem gm : G.IsMultiplicative :=
  (sqMult.pmul chiMult).mul isMultiplicative_zeta.natCast

private def liftMu : AF :=
  ⟨fun n ↦ if n.sqrt ^ 2 = n then moebius n.sqrt else 0, by simp⟩

private theorem square_iff (n : ℕ) : IsSquare n ↔ n.sqrt ^ 2 = n := by
  simpa only [IsSquare, pow_two, eq_comm] using (Nat.exists_mul_self n)

private theorem splitSq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a.Coprime b)
    (hs : IsSquare (a * b)) : IsSquare a := by
  apply Nat.isSquare_iff_even_factorization.mpr; intro p pp
  by_cases hp : p ∣ a
  · have nd : ¬p ∣ b := fun m ↦ pp.not_dvd_one (h ▸ Nat.dvd_gcd hp m)
    have := Nat.isSquare_iff_even_factorization.mp hs p pp;
    simpa only [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd nd, add_zero] using this
  · simp [Nat.factorization_eq_zero_of_not_dvd hp]

private theorem lm : liftMu.IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr; refine ⟨by decide +kernel, ?_⟩; intro a b ha hb h
  change
    (if (a * b).sqrt ^ 2 = a * b then _ else _) =
      (if a.sqrt ^ 2 = a then _ else _) * (if b.sqrt ^ 2 = b then _ else _)
  by_cases both : IsSquare (a * b)
  · have sb := splitSq hb ha h.symm (by simpa only [mul_comm b a] using both);
    obtain ⟨s, rfl⟩ := splitSq ha hb h both; obtain ⟨t, rfl⟩ := sb
    have root : (s * s * (t * t)).sqrt = s * t := by
      rw [show s * s * (t * t) = (s * t) * (s * t) by ring, Nat.sqrt_eq]
    simp only [root, Nat.sqrt_eq, pow_two]; rw [ite_eq_left (by ring)]; simp only [ite_true];
    apply isMultiplicative_moebius.map_mul_of_coprime;
    exact (h.of_dvd_left (dvd_mul_right s s)).of_dvd_right (dvd_mul_right t t)
  · rw [ite_eq_right ((square_iff _).not.mp both)]; by_cases sa : IsSquare a
    · have nb : ¬IsSquare b := fun sb ↦ both (sa.mul sb);
      rw [ite_eq_right ((square_iff _).not.mp nb), mul_zero]
    · rw [ite_eq_right ((square_iff _).not.mp sa), zero_mul]

private theorem musq {p : ℕ} (pp : p.Prime) (k : ℕ) :
    liftMu (p ^ k) = if k = 0 then 1 else if k = 2 then -1 else 0 := by
  by_cases e : k = 0; · subst k; simp only [pow_zero, ite_true]; exact lm.1
  by_cases e2 : k = 2;
  · subst k; change (if (p ^ 2).sqrt ^ 2 = p ^ 2 then _ else _) = _;
    simp [Nat.sqrt_eq', moebius_apply_prime pp]
  rw [ite_eq_right e, ite_eq_right e2]; change (if (p ^ k).sqrt ^ 2 = p ^ k then _ else _) = 0
  split_ifs with h; swap; · rfl
  have dv : (p ^ k).sqrt ∣ p ^ k := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (dvd_of_eq h)
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow pp).mp dv; rw [hj] at h ⊢; rw [← pow_mul] at h
  have k2 := Nat.pow_right_injective pp.two_le h
  rw [moebius_apply_prime_pow pp (by omega), ite_eq_right (by omega)]

private theorem ppSum (f g : AF) {p : ℕ} (pp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ i ∈ range (k + 1), f (p ^ i) * g (p ^ (k - i)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b),
    Nat.sum_divisors_prime_pow pp];
  apply sum_congr rfl; intro i hi; rw [Nat.pow_div (by have := mem_range.mp hi; omega) pp.pos]

private theorem termDiff (f : AF) {p : ℕ} (pp : p.Prime) (k : ℕ) :
    (liftMu * f) (p ^ k) = f (p ^ k) - (if 2 ≤ k then f (p ^ (k - 2)) else 0) := by
  rw [ppSum _ _ pp]; simp_rw [musq pp]; simp only [ite_mul, one_mul, neg_one_mul, zero_mul];
  have e (i : ℕ) :
    (if i = 0 then f (p ^ (k - i)) else if i = 2 then -(f (p ^ (k - i))) else 0) =
      (if i = 0 then f (p ^ (k - i)) else 0) - (if i = 2 then f (p ^ (k - i)) else 0) :=
    by split_ifs <;> simp_all
  simp_rw [e]; rw [sum_sub_distrib, sum_ite_eq', sum_ite_eq']; simp

private def geom (x y : ℤ) (k : ℕ) :=
  ∑ i ∈ range (k + 1), x ^ i * y ^ (k - i)

private theorem fpp {p : ℕ} (pp : p.Prime) (k : ℕ) :
    F (p ^ k) = geom ((p : ℤ) ^ 2) (chi p) k := by
  rw [F, ppSum _ _ pp]; apply sum_congr rfl
  intro i _; rw [signPow]; change ((p ^ i : ℕ) : ℤ) ^ 2 * _ = _; push_cast;
  rw [← pow_mul, ← pow_mul, mul_comm i 2]

private theorem gpp {p : ℕ} (pp : p.Prime) (k : ℕ) :
    G (p ^ k) = geom (((p : ℤ) ^ 2) * (chi p)) 1 k := by
  rw [G, ppSum _ _ pp]; apply sum_congr rfl; intro i _;
  have nz : p ^ (k - i) ≠ 0 := pow_ne_zero _ pp.ne_zero
  simp only [pmul_apply, zetaI, natCoe_apply, zeta_apply_ne nz, Nat.cast_one, one_pow,
    mul_one, signPow, mul_pow];
  change ((p ^ i : ℕ) : ℤ) ^ 2 * _ = _; push_cast; rw [← pow_mul, ← pow_mul, mul_comm i 2]

private theorem stepGeo (x y : ℤ) (k : ℕ) :
    geom x y (k + 2) = y ^ 2 * geom x y k + x ^ (k + 1) * y + x ^ (k + 2) := by
  unfold geom
  rw [sum_range_succ _ (k + 2), sum_range_succ _ (k + 1), mul_sum];
  simp only [Nat.sub_self, pow_zero, mul_one, show k + 2 - (k + 1) = 1 by omega, pow_one];
  congr 2; apply sum_congr rfl; intro i hi;
  rw [show k + 2 - i = (k - i) + 2 by have := mem_range.mp hi; omega, pow_add]; ring

private theorem twist (x c : ℤ) (c2 : c ^ 2 = 1) (k : ℕ) :
    geom (x * c) 1 k = c ^ k * geom x c k := by
  unfold geom; rw [mul_sum]; apply sum_congr rfl; intro i hi;
  have le : i ≤ k := by have := mem_range.mp hi; omega
  have e : c ^ k * c ^ (k - i) = c ^ i := by
    calc
      _ = c ^ i * (c ^ 2) ^ (k - i) := by rw [← pow_add, ← pow_mul, ← pow_add]; congr 1; omega
      _ = _ := by rw [c2, one_pow, mul_one]
  simp only [one_pow, mul_one, mul_pow]; linear_combination -(x ^ i) * e

private abbrev PF :=
  liftMu * F

private abbrev PG :=
  liftMu * G

private theorem oddlocal {p : ℕ} (pp : p.Prime) (po : p % 2 = 1) (k : ℕ) :
    PF (p ^ (k + 1)) = (p : ℤ) ^ (2 * k) * ((p : ℤ) ^ 2 + chi p) ∧
      PG (p ^ (k + 1)) = (chi p) ^ (k + 1) * PF (p ^ (k + 1)) := by
  have c2 : (chi p) ^ 2 = 1 := by
    change (sign p) ^ 2 = 1; unfold sign
    split_ifs <;> norm_num; omega
  rw [termDiff _ pp, termDiff _ pp]; simp only [fpp pp, gpp pp, twist _ _ c2];
  cases k with
  | zero => simp [geom, Finset.sum_range_succ]; ring
  | succ k =>
    simp only [show 2 ≤ k + 1 + 1 by omega, ite_true, show k + 1 + 1 - 2 = k by omega];
    rw [stepGeo, c2, one_mul]; constructor
    · rw [pow_mul]; ring
    · rw [pow_add (chi p) k 2, c2, mul_one]; ring

private def V (m : ℕ) : ℤ :=
  m.factorization.prod fun p e ↦ (p : ℤ) ^ (2 * (e - 1)) * ((p : ℤ) ^ 2 + chi p)

private theorem oddprod (m : ℕ) (hm : Odd m) : PF m = V m ∧ PG m = chi m * V m := by
  have nz : m ≠ 0 := by obtain ⟨k, h⟩ := hm; omega
  have loc (p : ℕ) (h : p ∈ m.factorization.support) :
    let t := m.factorization p
    PF (p ^ t) = (p : ℤ) ^ (2 * (t - 1)) * ((p : ℤ) ^ 2 + chi p) ∧
      PG (p ^ t) = chi (p ^ t) * PF (p ^ t) := by
    have nd := Finsupp.mem_support_iff.mp h; rw [Nat.support_factorization] at h
    obtain ⟨pp, dv, _⟩ := Nat.mem_primeFactors.mp h;
    obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero nd
    have odd : p % 2 = 1 :=
      pp.eq_two_or_odd.resolve_left
        (by
          rintro rfl
          exact
            Nat.prime_two.not_dvd_one
              ((Nat.coprime_two_left.mpr hm) ▸ Nat.dvd_gcd (dvd_refl 2) dv))
    dsimp only; rw [hv, signPow]; exact oddlocal pp odd v
  have f : PF m = V m := by
    rw [(lm.mul fm).multiplicative_factorization _ nz]
    apply prod_congr rfl; intro p h; exact (loc p h).1
  refine ⟨f, ?_⟩;
  rw [← f, (lm.mul gm).multiplicative_factorization _ nz,
    chiMult.multiplicative_factorization _ nz, (lm.mul fm).multiplicative_factorization _ nz];
  unfold Finsupp.prod; rw [← prod_mul_distrib]; apply prod_congr rfl; intro p h;
  exact (loc p h).2

private theorem zeror (x : ℤ) (k : ℕ) : geom x 0 k = x ^ k := by
  unfold geom; rw [sum_eq_single k]; · simp
  · intro i hi ne; have lt : i < k := by have := mem_range.mp hi; omega
    rw [zero_pow (by omega : k - i ≠ 0), mul_zero]
  · simp

private theorem zerol (k : ℕ) : geom 0 1 k = 1 := by
  unfold geom; rw [sum_eq_single 0]; · simp
  · intro i _ ne; simp [zero_pow ne]
  · simp

private theorem two (k : ℕ) :
    PF (2 ^ k) = 4 ^ k - (if 2 ≤ k then 4 ^ (k - 2) else 0) ∧
      PG (2 ^ k) = 1 - (if 2 ≤ k then 1 else 0) := by
  rw [termDiff _ Nat.prime_two, termDiff _ Nat.prime_two];
  simp only [fpp Nat.prime_two, gpp Nat.prime_two, show chi 2 = 0 by rfl, mul_zero, zeror,
    zerol];
  norm_num

private def R (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, (16 * sign (n / d) - 4 * sign d) * (d : ℤ) ^ 2

private def P (n : ℕ) : ℤ :=
  ∑ t ∈ n.divisors.filter (fun t ↦ t ^ 2 ∣ n), moebius t * R (n / t ^ 2)

private theorem raw (n : ℕ) : R n = 16 * F n - 4 * G n := by
  rw [F, G,
    show (sq * chi) n = ∑ d ∈ n.divisors, sq d * chi (n / d) by
      rw [ArithmeticFunction.mul_apply];
      exact Nat.sum_divisorsAntidiagonal (fun d e ↦ sq d * chi e),
    show (sq.pmul chi * zetaI) n = ∑ d ∈ n.divisors, sq d * chi d by
      exact coe_mul_zeta_apply];
  unfold R; rw [mul_sum, mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro d _;
  change _ = 16 * ((d : ℤ) ^ 2 * sign _) - 4 * ((d : ℤ) ^ 2 * sign _); ring

private theorem lift (f : AF) (n : ℕ) :
    (liftMu * f) n = ∑ t ∈ n.divisors.filter (fun t ↦ t ^ 2 ∣ n), moebius t * f (n / t ^ 2) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d e ↦ liftMu d * f e)]
  change (∑ d ∈ n.divisors, (if d.sqrt ^ 2 = d then moebius d.sqrt else 0) * f (n / d)) = _
  simp only [ite_mul, zero_mul, ← sum_filter]; symm
  refine
    sum_bij' (s := n.divisors.filter (fun t ↦ t ^ 2 ∣ n)) (t :=
      n.divisors.filter (fun d ↦ d.sqrt ^ 2 = d)) (fun t _ ↦ t ^ 2) (fun d _ ↦ d.sqrt) ?_ ?_
      ?_ ?_ ?_
  · intro t ht; obtain ⟨hd, h⟩ := mem_filter.mp ht;
    exact
      mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨h, (Nat.mem_divisors.mp hd).2⟩, by rw [Nat.sqrt_eq']⟩
  · intro d hd; obtain ⟨mem, eq⟩ := mem_filter.mp hd;
    obtain ⟨dv, nz⟩ := Nat.mem_divisors.mp mem; have h : d.sqrt ^ 2 ∣ n := eq.symm ▸ dv;
    exact
      mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨(dvd_pow_self _ (by decide : 2 ≠ 0)).trans h, nz⟩, h⟩
  · intro t _; exact Nat.sqrt_eq' _
  · intro d hd; exact (mem_filter.mp hd).2
  · intro t _; simp only [Nat.sqrt_eq']

private theorem scale (n : ℕ) : P n = 16 * PF n - 4 * PG n := by
  rw [lift, lift, mul_sum, mul_sum, ← sum_sub_distrib]; unfold P; apply sum_congr rfl;
  intro t _; rw [raw]; ring

private theorem product (a m : ℕ) (hm : Odd m) :
    P (2 ^ a * m) = (if a < 2 then 16 * 4 ^ a - 4 * chi m else 240 * 4 ^ (a - 2)) * V m := by
  have cop : (2 ^ a).Coprime m := (Nat.coprime_two_left.mpr hm).pow_left a
  rw [scale, (lm.mul fm).map_mul_of_coprime cop, (lm.mul gm).map_mul_of_coprime cop,
    (oddprod _ hm).1, (oddprod _ hm).2, (two a).1, (two a).2];
  by_cases lt : a < 2
  · simp only [ite_eq_left lt, ite_eq_right (not_le.mpr lt)]; ring
  · obtain ⟨k, e⟩ : ∃ k, a = k + 2 := ⟨a - 2, by omega⟩;
    rw [ite_eq_right lt, ite_eq_left (by omega : 2 ≤ a), e];
    simp only [Nat.add_sub_cancel, pow_add, show 2 ≤ k + 2 by omega, ite_true]; ring

private noncomputable def theta : ℤ[X] :=
  1 + (∑ j ∈ range 14, X ^ ((j + 1) ^ 2)) * C 2

private theorem coeff_step (p : ℤ[X]) (n : ℕ) :
    (p * theta).coeff n =
      p.coeff n +
        2 * (∑ j ∈ range 14, if (j + 1) ^ 2 ≤ n then p.coeff (n - (j + 1) ^ 2) else 0) := by
  rw [theta, mul_add, mul_one, ← mul_assoc, Finset.mul_sum, coeff_add, coeff_mul_C,
    finsetSum_coeff];
  simp only [coeff_mul_X_pow']; ring

private def tab (f : ℕ → ℤ) :=
  List.ofFn fun i : Fin 201 ↦ f i

private def value (l : List ℤ) (i : ℕ) :=
  l[i]?.getD 0

private theorem lookup (f : ℕ → ℤ) (i : ℕ) (hi : i < 201) : value (tab f) i = f i := by
  rw [value, tab, List.getElem?_ofFn, dite_eq_left hi]; rfl

private def scan : ℕ → List ℤ
  | 0 => tab fun n ↦ if n = 0 then 1 else 0
  | k + 1 =>
    tab fun n ↦
      value (scan k) n +
        2 * (∑ j ∈ range 14, if (j + 1) ^ 2 ≤ n then value (scan k) (n - (j + 1) ^ 2) else 0)

private theorem correct (k n : ℕ) (hn : n < 201) : (theta ^ k).coeff n = value (scan k) n := by
  induction k generalizing n with
  | zero => rw [pow_zero, coeff_one, scan, lookup _ n hn]
  | succ k ih =>
    rw [pow_succ, coeff_step, scan, lookup _ n hn, ih n hn]; congr 2; apply sum_congr rfl;
    intro i _; split_ifs; · exact ih _ (by omega)
    · rfl

private def rawList :=
  (List.range' 1 200).map R

private def primList :=
  (List.range' 1 200).map P

private theorem checked : scan 6 = 1 :: rawList := by decide +kernel

private theorem rawCoeff (n : ℕ) (pos : 1 ≤ n) (hi : n ≤ 200) : (theta ^ 6).coeff n = R n := by
  rw [correct _ _ (by omega), checked]; obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [value, rawList, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range',
    show k < 200 by omega, one_mul, Option.map_some, Option.getD_some, Nat.add_comm 1 k]

private def selected : List ℕ :=
  [45, 72, 144, 180, 200]

private theorem points :
    selected.map (fun n ↦ (R n, P n)) =
      [(22776, 22464), (74460, 69120), (298716, 276480), (478296, 449280),
        (664020, 624000)] :=
  by decide +kernel

private theorem totals : rawList.sum = 41775800 ∧ primList.sum = 41053048 := by decide +kernel

/-- **The dyadic factor for primitive representations by six squares**

For $n=2^a m>0$ with $m$ odd, let $\chi$ be zero on even integers and $1,-1$ on
$1,3\pmod4$. Cohen's Eisenstein expansion gives the signed, ordered six-square count
$R(n)=\sum_{d\mid n}(16\chi(n/d)-4\chi(d))d^2$, with zero coordinates allowed. Removing
common factors gives $P(n)=\sum_{t^2\mid n}\mu(t)R(n/t^2)$. Put
$V(m)=\prod_{p^e\parallel m}p^{2e-2}(p^2+\chi(p))$. Then
$P(n)=(16\cdot4^a-4\chi(m))V(m)$ for $a=0,1$, and $P(n)=240\cdot4^{a-2}V(m)$ for
$a\ge2$. Through degree 200 the sixth power of $1+2\sum_{r=1}^{14}q^{r^2}$ verifies
$R$ directly. The total and primitive counts in positive degrees through 200 are
$41775800$ and $41053048$; in degree 180 they are $478296$ and $449280$.

Source: Henri Cohen, [An Introduction to Modular Forms](https://arxiv.org/pdf/1809.10907#page=50),
§6.5, p. 50, the two weight-three Eisenstein series and their six-square formula. The
primitive product follows from the divisor identity, not a new proof of modularity. -/
public theorem primitive_six_square_coefficients_at_the_dyadic_prime :
    let χ (n : ℕ) : ℤ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0
    let R (n : ℕ) : ℤ := ∑ d ∈ n.divisors, (16 * χ (n / d) - 4 * χ d) * (d : ℤ) ^ 2
    let P (n : ℕ) : ℤ :=
      ∑ t ∈ n.divisors.filter (fun t ↦ t ^ 2 ∣ n),
        ArithmeticFunction.moebius t * R (n / t ^ 2)
    let V (m : ℕ) : ℤ :=
      m.factorization.prod fun p e ↦ (p : ℤ) ^ (2 * (e - 1)) * ((p : ℤ) ^ 2 + χ p)
    let T : ℤ[X] := 1 + (∑ j ∈ range 14, X ^ ((j + 1) ^ 2)) * C 2
    (∀ a m : ℕ,
        Odd m →
          P (2 ^ a * m) = (if a < 2 then 16 * 4 ^ a - 4 * χ m else 240 * 4 ^ (a - 2)) * V m) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ 200 → (T ^ 6).coeff n = R n) ∧
        [45, 72, 144, 180, 200].map (fun n ↦ (R n, P n)) =
            [(22776, 22464), (74460, 69120), (298716, 276480), (478296, 449280),
              (664020, 624000)] ∧
          ((List.range' 1 200).map R).sum = 41775800 ∧
            ((List.range' 1 200).map P).sum = 41053048 :=
  by intro c r p v t; exact ⟨product, rawCoeff, points, totals⟩

end MetaMathlibExt
