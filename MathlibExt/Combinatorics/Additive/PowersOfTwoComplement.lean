/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Nat
import MathlibExt.NumberTheory.GaussPrimitiveRoots

/-!
# A thin additive complement of the powers of two

For each positive `j`, take the positive multiples of `5^j` and their successors below
`2^(5^(j+1))`. Their union contains `O(N / log N)` elements in `[1, N]` for all sufficiently
large `N`, and every sufficiently large natural number is the sum of a power of two and an
element of the union. For coverage we choose one of two consecutive residues to be a unit
modulo `5^j` and use the fact that `2` generates those units. For the counting estimate we
separate the small cutoffs from the bands contained in two residue classes.

## References

* I. Ruzsa, Jr., *On a problem of P. Erdős*, Canadian Mathematical Bulletin 15 (1972),
  309–310, construction (2) and the argument on p. 309. https://doi.org/10.4153/CMB-1972-058-2
* T. F. Bloom, *Erdős Problems*, Problem #221. https://www.erdosproblems.com/221
* The proof uses the lifting criterion `GaussPrimitiveRoots.isPrimitiveRoot_prime_pow`
  from `MathlibExt.NumberTheory.GaussPrimitiveRoots`.

Source: T. F. Bloom, Erdős Problems, Problem #221, https://www.erdosproblems.com/221 (status PROVED
(LEAN)). UnsolvedMath record UM-30006774 (`EP-221`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

open Set
open scoped Nat

namespace MathlibExt.Combinatorics.Additive.PowersOfTwoComplement

private def cutoff (j : ℕ) : ℕ := (2 ^ (5 ^ j : ℕ))

/-- **A cutoff variant of Ruzsa's construction.** For each positive `j`, the set includes all
positive multiples of `5^j` and their successors that are strictly less than `2^(5^(j+1))`. -/
public def ruzsaSet : Set ℕ :=
  {a | ∃ j q e : ℕ, 0 < j ∧ 0 < q ∧ e ≤ 1 ∧ a = 5 ^ j * q + e ∧ a < cutoff (j + 1)}

/-- **Membership below the first cutoff.** Below `2^25`, a natural number is in `ruzsaSet`
exactly when it is at least `5` and has remainder `0` or `1` modulo `5`. -/
public theorem mem_ruzsaSet_iff_of_lt {a : ℕ} (h : a < 2 ^ 25) :
    a ∈ ruzsaSet ↔ 5 ≤ a ∧ (a % 5 = 0 ∨ a % 5 = 1) := by
  constructor
  · rintro ⟨j, q, e, hj, hq, he, rfl, -⟩
    obtain ⟨r, hr⟩ := dvd_pow_self (5 : ℕ) (Nat.ne_of_gt hj)
    have hrpos : 0 < r := by
      refine Nat.pos_of_ne_zero ?_
      rintro rfl
      simp at hr
    have hprod := Nat.mul_pos hrpos hq
    rw [hr, mul_assoc]
    have hm : (5 * (r * q) + e) % 5 = e := by
      simp [Nat.add_mod, Nat.mod_eq_of_lt (by omega : e < 5)]
    exact ⟨by omega, by rw [hm]; omega⟩
  · rintro ⟨ha, hm⟩
    refine ⟨1, a / 5, a % 5, by decide, Nat.div_pos ha (by decide), by omega, ?_, h⟩
    rw [pow_one, Nat.add_comm, Nat.mod_add_div]

private theorem exists_band {N : ℕ} (hN : 32 ≤ N) :
    ∃ n : ℕ, cutoff (n + 1) ≤ N ∧ N < cutoff (n + 2) := by
  let l := Nat.log 2 N
  have hN0 : N ≠ 0 := by omega
  have h5 : 5 ≤ l := Nat.le_log_of_pow_le (by decide) hN
  have hl0 : l ≠ 0 := by omega
  have hn : 1 ≤ Nat.log 5 l := Nat.le_log_of_pow_le (by decide) (by simpa using h5)
  obtain ⟨n, hn'⟩ : ∃ n : ℕ, Nat.log 5 l = n + 1 := ⟨Nat.log 5 l - 1, by omega⟩
  refine ⟨n, Nat.pow_le_of_le_log hN0 (Nat.pow_le_of_le_log hl0 hn'.ge), ?_⟩
  apply (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hN0).mp
  exact (Nat.log_lt_iff_lt_pow (by decide : 1 < 5) hl0).mp (by omega)

private theorem two_isPrimitiveRoot_five_pow (n : ℕ) :
    IsPrimitiveRoot ((2 : ℕ) : ZMod (5 ^ (n + 1))) (Nat.totient (5 ^ (n + 1))) := by
  have hbase : IsPrimitiveRoot ((2 : ℕ) : ZMod 5) (Nat.totient 5) := by
    rw [Nat.totient_prime (by decide : Nat.Prime 5)]
    refine IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide) ?_
    intro k hk hlt
    have h : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases h with rfl | rfl | rfl <;> decide
  cases n with
  | zero => exact hbase
  | succ n =>
    exact MathlibExt.NumberTheory.GaussPrimitiveRoots.isPrimitiveRoot_prime_pow
      5 (by decide) (by decide) 2 hbase (by decide) (n + 1 + 1) (by omega)

-- Read the powers of a primitive root in the finite group of units, not in the whole ring.
private theorem exists_pow_modEq {n x : ℕ} (hx : x.Coprime 5) :
    ∃ k < 5 ^ n * 4, 2 ^ k ≡ x [MOD 5 ^ (n + 1)] := by
  classical
  let m := 5 ^ (n + 1)
  let : NeZero m := ⟨by dsimp [m]; positivity⟩
  let g : (ZMod m)ˣ := ZMod.unitOfCoprime 2 ((by decide : Nat.Coprime 2 5).pow_right (n + 1))
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime x (hx.pow_right (n + 1))
  have hg : orderOf g = Nat.totient m := by
    rw [← orderOf_units, ZMod.coe_unitOfCoprime]
    exact (two_isPrimitiveRoot_five_pow n).eq_orderOf.symm
  have htop : Subgroup.zpowers g = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hu : u ∈ Subgroup.zpowers g := by simp [htop]
  rw [mem_zpowers_iff_mem_range_orderOf] at hu
  obtain ⟨k, hk, hku⟩ := Finset.mem_image.mp hu
  have hk' := Finset.mem_range.mp hk
  rw [hg, Nat.totient_prime_pow_succ (by decide : Nat.Prime 5)] at hk'
  refine ⟨k, hk', (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  simpa only [g, u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_pow] using
    congrArg (fun y : (ZMod m)ˣ => (y : ZMod m)) hku

private theorem exists_representation {N : ℕ} (hN : 32 ≤ N) :
    ∃ k : ℕ, ∃ a ∈ ruzsaSet, N = 2 ^ k + a := by
  obtain ⟨n, hlo, hhi⟩ := exists_band hN
  have hp : Nat.Prime 5 := by decide
  obtain ⟨x, e, hNxe, he, hx⟩ : ∃ x e : ℕ, N = x + e ∧ e ≤ 1 ∧ x.Coprime 5 := by
    by_cases h : 5 ∣ N
    · refine ⟨N - 1, 1, by omega, le_rfl, ?_⟩
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd
      have hsub := Nat.dvd_sub h hd
      have : N - (N - 1) = 1 := by omega
      exact hp.not_dvd_one (this ▸ hsub)
    · exact ⟨N, 0, (Nat.add_zero _).symm, Nat.zero_le _, ((hp.coprime_iff_not_dvd).2 h).symm⟩
  obtain ⟨k, hk, hc⟩ := exists_pow_modEq (n := n) hx
  have hk' : k + 1 < 5 ^ (n + 1) := by
    have hm : 0 < (5 : ℕ) ^ n := by positivity
    rw [pow_succ]
    omega
  have hpow : 2 ^ k + 1 < cutoff (n + 1) := by
    calc
      2 ^ k + 1 ≤ 2 ^ (k + 1) := by
        rw [pow_succ]
        have : 0 < (2 : ℕ) ^ k := by positivity
        omega
      _ < cutoff (n + 1) := Nat.pow_lt_pow_right (by decide) hk'
  have hkx : 2 ^ k < x := by omega
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hkx.le).mp hc
  have hqpos : 0 < q := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hq
    omega
  have hrepr : N = 2 ^ k + (5 ^ (n + 1) * q + e) := by omega
  refine ⟨k, _, ⟨n + 1, q, e, by omega, hqpos, he, rfl, ?_⟩, hrepr⟩
  exact (Nat.le_add_left _ _).trans_lt (hrepr ▸ hhi)

-- Earlier bands lie below a single cutoff. Every later band has the same two residues
-- modulo `5^n`, with the quotients of their positive multiples bounded by `N / 5^n`.
private theorem ncard_inter_le (N n : ℕ) :
    (ruzsaSet ∩ Icc 1 N).ncard ≤ cutoff n + 2 * (N / 5 ^ n) := by
  let Q := Icc 1 (N / 5 ^ n)
  let f : ℕ → ℕ := fun q => 5 ^ n * q
  let g : ℕ → ℕ := fun q => 5 ^ n * q + 1
  have hQ : Q.Finite := finite_Icc _ _
  have hsub : ruzsaSet ∩ Icc 1 N ⊆ Icc 1 (cutoff n) ∪ (f '' Q ∪ g '' Q) := by
    rintro a ⟨⟨j, q, e, _, hq, he, rfl, ha⟩, hmem⟩
    rcases lt_or_ge j n with hj | hj
    · left
      refine ⟨hmem.1, ha.le.trans ?_⟩
      exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
    · right
      obtain ⟨r, hr⟩ := pow_dvd_pow (5 : ℕ) hj
      have hmul : 5 ^ j * q = 5 ^ n * (r * q) := by rw [hr, mul_assoc]
      have hb : r * q ∈ Q := by
        refine ⟨?_, (Nat.le_div_iff_mul_le (by positivity)).2 ?_⟩
        · have : 0 < (5 : ℕ) ^ j * q := by positivity
          rw [hmul] at this
          exact Nat.one_le_iff_ne_zero.mpr (fun hz => by simp [hz] at this)
        · rw [mul_comm (r * q), ← hmul]
          exact (Nat.le_add_right _ _).trans hmem.2
      have : e = 0 ∨ e = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl ⟨r * q, hb, by simpa [f] using hmul.symm⟩
      · exact Or.inr ⟨r * q, hb, by simp [g, hmul]⟩
  calc
    _ ≤ (Icc 1 (cutoff n) ∪ (f '' Q ∪ g '' Q)).ncard :=
      ncard_le_ncard hsub ((finite_Icc _ _).union ((hQ.image f).union (hQ.image g)))
    _ ≤ (Icc 1 (cutoff n)).ncard + ((f '' Q).ncard + (g '' Q).ncard) :=
      (ncard_union_le _ _).trans (Nat.add_le_add_left (ncard_union_le _ _) _)
    _ ≤ (Icc 1 (cutoff n)).ncard + (Q.ncard + Q.ncard) :=
      Nat.add_le_add_left (Nat.add_le_add (ncard_image_le hQ) (ncard_image_le hQ)) _
    _ = _ := by simp [Q, two_mul]

private theorem counting_bound {N : ℕ} (hN : 32 ≤ N) :
    ((ruzsaSet ∩ Icc 1 N).ncard : ℝ) ≤ (75 * Real.log 2) * N / Real.log N := by
  obtain ⟨n, hlo, hhi⟩ := exists_band hN
  have hsmall : cutoff n * 5 ^ n ≤ N := by
    have hm : (5 : ℕ) ^ n ≤ cutoff n := (Nat.lt_pow_self (by decide : 1 < 2)).le
    calc
      cutoff n * 5 ^ n ≤ cutoff n * cutoff n := Nat.mul_le_mul_left _ hm
      _ = cutoff n ^ 2 := (sq _).symm
      _ ≤ cutoff n ^ 5 := Nat.pow_le_pow_right (by unfold cutoff; positivity) (by decide)
      _ = cutoff (n + 1) := by rw [cutoff, cutoff, ← pow_mul, pow_succ 5 n]
      _ ≤ N := hlo
  have hcount : (ruzsaSet ∩ Icc 1 N).ncard * 5 ^ n ≤ 3 * N := by
    have hlarge := Nat.div_mul_le_self N (5 ^ n)
    calc
      _ ≤ (cutoff n + 2 * (N / 5 ^ n)) * 5 ^ n := Nat.mul_le_mul_right _ (ncard_inter_le N n)
      _ = cutoff n * 5 ^ n + 2 * (N / 5 ^ n * 5 ^ n) := by rw [Nat.add_mul, Nat.mul_assoc]
      _ ≤ 3 * N := by omega
  have hN1 : 1 < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog : Real.log (N : ℝ) ≤ (5 : ℝ) ^ n * (25 * Real.log 2) := by
    have hhi' : (N : ℝ) ≤ (2 : ℝ) ^ (5 ^ (n + 2) : ℕ) := by exact_mod_cast hhi.le
    calc
      _ ≤ Real.log ((2 : ℝ) ^ (5 ^ (n + 2) : ℕ)) := Real.log_le_log (by positivity) hhi'
      _ = _ := by rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat, pow_add]; norm_num; ring
  have hcount' : ((ruzsaSet ∩ Icc 1 N).ncard : ℝ) * (5 : ℝ) ^ n ≤ 3 * N := by
    exact_mod_cast hcount
  rw [le_div_iff₀ (Real.log_pos hN1)]
  calc
    _ ≤ ((ruzsaSet ∩ Icc 1 N).ncard : ℝ) * ((5 : ℝ) ^ n * (25 * Real.log 2)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ * (25 * Real.log 2) := by rw [mul_assoc]
    _ ≤ (3 * N) * (25 * Real.log 2) := mul_le_mul_of_nonneg_right hcount' (by positivity)
    _ = _ := by ring

end MathlibExt.Combinatorics.Additive.PowersOfTwoComplement

@[expose] public section

namespace MathlibExt.NumberTheory.PowersOfTwoAdditiveComplementErdosProblem221Wanted

/-- Erdős Problem 221: there is `A ⊆ ℕ` with `|A ∩ [1, N]| ≪ N / log N` for all large `N` such
that every large integer is `2^k + a` with `k ≥ 0` and `a ∈ A`. -/
def thinComplementOfPowersOfTwo : Prop :=
  ∃ A : Set ℕ, (∃ C : ℝ, ∀ᶠ N : ℕ in Filter.atTop,
      ((A ∩ Set.Icc 1 N).ncard : ℝ) ≤ C * N / Real.log N) ∧
    ∀ᶠ n : ℕ in Filter.atTop, ∃ k : ℕ, ∃ a ∈ A, n = 2 ^ k + a

/-- **A thin additive complement of the powers of two (Erdős Problem 221).**
There is a set `A ⊆ ℕ` and a real constant `C` such that `|A ∩ [1, N]| ≤ C * N / log N`
for all sufficiently large `N`, and every sufficiently large `n` is `2^k + a` for some
`k : ℕ` and `a ∈ A`.

The proof uses `ruzsaSet`, a cutoff variant of Ruzsa's construction: it cuts off the element
`5^j * q + e`, whereas Ruzsa's paper places a cutoff on the multiplier `q`. -/
theorem thinComplementOfPowersOfTwo_holds : thinComplementOfPowersOfTwo := by
  open MathlibExt.Combinatorics.Additive.PowersOfTwoComplement in
  exact ⟨ruzsaSet, ⟨75 * Real.log 2, Filter.eventually_atTop.2 ⟨32, fun _ => counting_bound⟩⟩,
    Filter.eventually_atTop.2 ⟨32, fun _ => exists_representation⟩⟩

end MathlibExt.NumberTheory.PowersOfTwoAdditiveComplementErdosProblem221Wanted
