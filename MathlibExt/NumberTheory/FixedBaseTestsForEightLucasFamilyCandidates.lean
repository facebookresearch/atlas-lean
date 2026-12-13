/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # Fixed-base tests on eight values of two Lucas families -/

namespace MetaMathlibExt
private abbrev radix (i : Fin 8) :=
  if i.val < 4 then 2 else 3

private def u (i : Fin 8) : ℕ :=
  (radix i) ^ (2 ^ (i.val % 4 + 1))

private def N (i : Fin 8) :=
  u i * u i - u i + 1

private def base (i : Fin 8) :=
  if i.val < 4 then 7 else 2

private def facs : Fin 8 → List ℕ :=
  ![[13], [241], [97, 673], [193, 22253377], [73], [6481], [97, 577, 769],
    [76801, 24127552321]]

private def checks : Fin 8 → ℕ × ℕ × ℕ :=
  ![(12, 1, 1), (240, 1, 1), (62566, 59753, 97), (3261209202, 3752784255, 193), (64, 1, 1),
    (6400, 1, 1), (26921090, 9458762, 55969), (1283741968425381, 1053929646406920, 1)]

private theorem reducePow (p a n : ℕ) :
    ((Nat.powMod a n p : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  rw [Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow]

private theorem prime13 : Nat.Prime 13 := by norm_num

private theorem prime73 : Nat.Prime 73 := by norm_num

private theorem prime97 : Nat.Prime 97 := by norm_num

private theorem prime193 : Nat.Prime 193 := by norm_num

private theorem prime241 : Nat.Prime 241 := by norm_num

private theorem prime577 : Nat.Prime 577 := by norm_num

private theorem prime673 : Nat.Prime 673 := by norm_num

private theorem prime769 : Nat.Prime 769 := by norm_num

private theorem prime6481 : Nat.Prime 6481 := by norm_num

private theorem prime2 : Nat.Prime 2 := by norm_num

private theorem prime3 : Nat.Prime 3 := by norm_num

private theorem prime5 : Nat.Prime 5 := by norm_num

private theorem prime76801 : Nat.Prime 76801 := by
  apply lucas_primality 76801 ((17 : ℕ) : ZMod 76801)
  · exact (reducePow 76801 17 (76801 - 1)).symm.trans (by decide +kernel)
  · intro q hq hd
    have part : q ∈ ([2, 3, 5] : List ℕ) := by
      have h : q ∣ (2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 3 * 5 * 5 : ℕ) := hd
      simp only [hq.dvd_mul, (Nat.prime_dvd_prime_iff_eq hq prime2),
        (Nat.prime_dvd_prime_iff_eq hq prime3), (Nat.prime_dvd_prime_iff_eq hq prime5)] at h
      simpa [List.mem_cons, List.not_mem_nil, or_false] using
        (by tauto : q = 2 ∨ q = 3 ∨ q = 5)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at part
    rcases part with rfl | rfl | rfl <;> rw [← reducePow 76801 17] <;> decide +kernel

private theorem prime47 : Nat.Prime 47 := by norm_num

private theorem prime137 : Nat.Prime 137 := by norm_num

private theorem prime115903 : Nat.Prime 115903 := by
  apply lucas_primality 115903 ((3 : ℕ) : ZMod 115903)
  · exact (reducePow 115903 3 (115903 - 1)).symm.trans (by decide +kernel)
  · intro q hq hd
    have part : q ∈ ([2, 3, 47, 137] : List ℕ) := by
      have h : q ∣ (2 * 3 * 3 * 47 * 137 : ℕ) := hd
      simp only [hq.dvd_mul, (Nat.prime_dvd_prime_iff_eq hq prime2),
        (Nat.prime_dvd_prime_iff_eq hq prime3), (Nat.prime_dvd_prime_iff_eq hq prime47),
        (Nat.prime_dvd_prime_iff_eq hq prime137)] at h
      simpa [List.mem_cons, List.not_mem_nil, or_false] using
        (by tauto : q = 2 ∨ q = 3 ∨ q = 47 ∨ q = 137)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at part
    rcases part with rfl | rfl | rfl | rfl <;> rw [← reducePow 115903 3] <;> decide +kernel

private theorem prime22253377 : Nat.Prime 22253377 := by
  apply lucas_primality 22253377 ((5 : ℕ) : ZMod 22253377)
  · exact (reducePow 22253377 5 (22253377 - 1)).symm.trans (by decide +kernel)
  · intro q hq hd
    have part : q ∈ ([2, 3, 115903] : List ℕ) := by
      have h : q ∣ (2 * 2 * 2 * 2 * 2 * 2 * 3 * 115903 : ℕ) := hd
      simp only [hq.dvd_mul, (Nat.prime_dvd_prime_iff_eq hq prime2),
        (Nat.prime_dvd_prime_iff_eq hq prime3),
        (Nat.prime_dvd_prime_iff_eq hq prime115903)] at h
      simpa [List.mem_cons, List.not_mem_nil, or_false] using
        (by tauto : q = 2 ∨ q = 3 ∨ q = 115903)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at part
    rcases part with rfl | rfl | rfl <;> rw [← reducePow 22253377 5] <;> decide +kernel

private theorem prime11 : Nat.Prime 11 := by norm_num

private theorem prime197 : Nat.Prime 197 := by norm_num

private theorem prime1933 : Nat.Prime 1933 := by norm_num

private theorem prime25132867 : Nat.Prime 25132867 := by
  apply lucas_primality 25132867 ((5 : ℕ) : ZMod 25132867)
  · exact (reducePow 25132867 5 (25132867 - 1)).symm.trans (by decide +kernel)
  · intro q hq hd
    have part : q ∈ ([2, 3, 11, 197, 1933] : List ℕ) := by
      have h : q ∣ (2 * 3 * 11 * 197 * 1933 : ℕ) := hd
      simp only [hq.dvd_mul, (Nat.prime_dvd_prime_iff_eq hq prime2),
        (Nat.prime_dvd_prime_iff_eq hq prime3), (Nat.prime_dvd_prime_iff_eq hq prime11),
        (Nat.prime_dvd_prime_iff_eq hq prime197),
        (Nat.prime_dvd_prime_iff_eq hq prime1933)] at h
      simpa [List.mem_cons, List.not_mem_nil, or_false] using
        (by tauto : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 197 ∨ q = 1933)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at part
    rcases part with rfl | rfl | rfl | rfl | rfl <;> rw [← reducePow 25132867 5] <;>
      decide +kernel

private theorem prime24127552321 : Nat.Prime 24127552321 := by
  apply lucas_primality 24127552321 ((17 : ℕ) : ZMod 24127552321)
  · exact (reducePow 24127552321 17 (24127552321 - 1)).symm.trans (by decide +kernel)
  · intro q hq hd
    have part : q ∈ ([2, 3, 5, 25132867] : List ℕ) := by
      have h : q ∣ (2 * 2 * 2 * 2 * 2 * 2 * 3 * 5 * 25132867 : ℕ) := hd
      simp only [hq.dvd_mul, (Nat.prime_dvd_prime_iff_eq hq prime2),
        (Nat.prime_dvd_prime_iff_eq hq prime3), (Nat.prime_dvd_prime_iff_eq hq prime5),
        (Nat.prime_dvd_prime_iff_eq hq prime25132867)] at h
      simpa [List.mem_cons, List.not_mem_nil, or_false] using
        (by tauto : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 25132867)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at part
    rcases part with rfl | rfl | rfl | rfl <;> rw [← reducePow 24127552321 17] <;>
      decide +kernel

private theorem allprime : ∀ i : Fin 8, ∀ p ∈ facs i, Nat.Prime p := by
  intro i; fin_cases i
  · intro p h; change p ∈ ([13] : List ℕ) at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl; exact prime13
  · intro p h; change p ∈ ([241] : List ℕ) at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl; exact prime241
  · intro p h; change p ∈ ([97, 673] : List ℕ) at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;>
      first
      | exact prime97
      | exact prime673
  · intro p h; change p ∈ ([193, 22253377] : List ℕ) at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;>
      first
      | exact prime193
      | exact prime22253377
  · intro p h; change p ∈ ([73] : List ℕ) at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl; exact prime73
  · intro p h; change p ∈ ([6481] : List ℕ) at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl; exact prime6481
  · intro p h; change p ∈ ([97, 577, 769] : List ℕ) at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;>
      first
      | exact prime97
      | exact prime577
      | exact prime769
  · intro p h; change p ∈ ([76801, 24127552321] : List ℕ) at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;>
      first
      | exact prime76801
      | exact prime24127552321

private theorem accept (i : Fin 8) : (N i).Prime ↔ i.val % 4 < 2 := by
  have prod : ∀ i : Fin 8, (facs i).prod = N i := by decide +kernel
  have ids : (facs i).Perm (N i).primeFactorsList :=
    Nat.primeFactorsList_unique (prod i) (allprime i)
  constructor
  · intro pn; rw [Nat.primeFactorsList_prime pn] at ids; have h := ids.length_eq
    contrapose! h;
    exact
      (by decide +kernel : ∀ j : Fin 8, 2 ≤ j.val % 4 → (facs j).length ≠ [N j].length) i h
  · intro h;
    have mem : N i ∈ facs i :=
      (by decide +kernel : ∀ j : Fin 8, j.val % 4 < 2 → N j ∈ facs j) i h
    exact allprime i _ mem

private def res (i : Fin 8) :=
  Nat.powMod (base i) ((N i - 1) / radix i) (N i)

private def full (i : Fin 8) :=
  Nat.powMod (base i) (N i - 1) (N i)

private theorem passes (i : Fin 8) :
    (N i).Prime ↔
      if i.val < 4 then res i = N i - 1 else full i = 1 ∧ (res i - 1).gcd (N i) = 1 := by
  rw [accept]
  exact
    (by decide +kernel :
        ∀ i : Fin 8,
          i.val % 4 < 2 ↔
            if i.val < 4 then res i = N i - 1 else full i = 1 ∧ (res i - 1).gcd (N i) = 1)
      i

private theorem orders (i : Fin 8) (h : (N i).Prime) :
    orderOf ((base i : ZMod (N i)) ^ ((N i - 1) / u i)) = u i := by
  let v : ZMod (N i) := (Nat.powMod (base i) ((N i - 1) / u i) (N i) : ℕ)
  have link : v = (base i : ZMod (N i)) ^ ((N i - 1) / u i) := reducePow _ _ _
  rw [← link]; apply orderOf_eq_of_pow_and_pow_div_prime
  · refine (reducePow (N i) _ _).symm.trans ?_
    have all :
      ∀ i : Fin 8,
        i.val % 4 < 2 →
          (((Nat.powMod (Nat.powMod (base i) ((N i - 1) / u i) (N i)) (u i) (N i)) : ℕ) :
              ZMod (N i)) =
            1 :=
      by decide +kernel
    exact all i ((accept i).mp h)
  · intro q hq hd;
    have hp : q = radix i := by
      dsimp [u] at hd; have := hq.dvd_of_dvd_pow hd
      exact
        (Nat.prime_dvd_prime_iff_eq hq ((by decide : ∀ i : Fin 8, Nat.Prime (radix i)) i)).mp
          this
    subst q; change ((Nat.powMod (base i) ((N i - 1) / u i) (N i) : ℕ) : ZMod (N i)) ^ _ ≠ _
    rw [← reducePow]
    exact
      (by decide +kernel :
          ∀ i : Fin 8,
            i.val % 4 < 2 →
              (((Nat.powMod (Nat.powMod (base i) ((N i - 1) / u i) (N i)) ((u i) / radix i)
                      (N i)) :
                    ℕ) :
                  ZMod (N i)) ≠
                1)
        i ((accept i).mp h)

/-- **Two fixed bases distinguish eight near-square Lucas candidates**

For $b=2,3$ and $j=2,3,4,5$ let $u=b^{2^{j-1}}$ and $n=u^2-u+1$. For $b=2$ check
$7^{(n-1)/2}=-1\pmod n$; for $b=3$ check $2^{n-1}=1\pmod n$ and
$\gcd(2^{(n-1)/3}-1,n)=1$. Both families pass at $j=2,3$ only, with primes $13,241$
and $73,6481$. The composite dyadic values factor as $97\cdot673$ and $193\cdot22253377$;
the ternary ones as $97\cdot577\cdot769$ and $76801\cdot24127552321$. For the last,
the gcd is one but the full power is $1053929646406920$ modulo $1853020145805121$.
In each prime case $a^{(n-1)/u}$ has exact order $u$, with $a=7$ or $2$ respectively.

Source: Carl Pomerance, [Primality testing: variations on a theme of Lucas](https://math.dartmouth.edu/~carlp/lucasprime3.pdf#page=4),
§4, Examples 1–2, manuscript pp. 4–5. The eight tests and prime factorizations are
computed for these candidates. -/
public theorem fixed_base_tests_for_eight_lucas_family_candidates :
    let b (i : Fin 8) := if i.val < 4 then 2 else 3
    let u (i : Fin 8) : ℕ := (b i) ^ (2 ^ (i.val % 4 + 1))
    let n (i : Fin 8) := u i * u i - u i + 1
    let a (i : Fin 8) := if i.val < 4 then 7 else 2
    let fs : Fin 8 → List ℕ :=
      ![[13], [241], [97, 673], [193, 22253377], [73], [6481], [97, 577, 769],
        [76801, 24127552321]]
    let tests : Fin 8 → ℕ × ℕ × ℕ :=
      ![(12, 1, 1), (240, 1, 1), (62566, 59753, 97), (3261209202, 3752784255, 193),
        (64, 1, 1), (6400, 1, 1), (26921090, 9458762, 55969),
        (1283741968425381, 1053929646406920, 1)]
    ∀ i : Fin 8,
      let r := Nat.powMod (a i) ((n i - 1) / b i) (n i)
      let t := Nat.powMod (a i) (n i - 1) (n i)
      (fs i).prod = n i ∧
        (∀ q ∈ fs i, Nat.Prime q) ∧
          (r, t, (r - 1).gcd (n i)) = tests i ∧
            (n i).Prime = (i.val % 4 < 2) ∧
              ((n i).Prime ↔
                  if i.val < 4 then r = n i - 1 else t = 1 ∧ (r - 1).gcd (n i) = 1) ∧
                u i ∣ n i - 1 ∧
                  n i < (u i) ^ 2 ∧
                    ((n i).Prime → orderOf ((a i : ZMod (n i)) ^ ((n i - 1) / u i)) = u i) := by
  intro b u n a fs tests i r t
  exact
    ⟨(by decide +kernel : ∀ j : Fin 8, (facs j).prod = N j) i, allprime i,
      (by decide +kernel : ∀ j : Fin 8, (res j, full j, (res j - 1).gcd (N j)) = checks j) i,
      propext (accept i), passes i,
      (by decide +kernel : ∀ j : Fin 8, MetaMathlibExt.u j ∣ N j - 1) i,
      (by decide +kernel : ∀ j : Fin 8, N j < (MetaMathlibExt.u j) ^ 2) i, orders i⟩

end MetaMathlibExt
