/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasPeriodSetEqLucasPeriodOrbitLcm
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.GCD.Basic
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageMulMemLucasPeriodSetOfPrimeFactors

/-!
# Divisibility and multiplicativity of the orbit lcm

This module proves `MetaMathlibExt.lucasPeriodOrbitLcm_dvd_of_dvd`, covering divisors of a
starting modulus, divisors of its period iterates, coprime products, and prime powers,
under the positive-modulus and closing-orbit hypotheses in the theorem. The divisor cases
follow from monotonicity of the period together with a pigeonhole argument on bounded
orbits; the coprime-product case also uses that the period of a least common multiple
divides the least common multiple of the periods. The prime-power case goes through the
period set: the least common multiple of `p ^ i` with `L(p)` lies in the period set, so the
orbit of `p ^ i` closes by way of the orbit of that multiple.

## Main results

* `MetaMathlibExt.lucasPeriodOrbitLcm_dvd_of_dvd`

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Corollary 2.4
  (`integers-2024-A36-cor-2-4`).
-/

namespace MetaMathlibExt

@[expose] public section

/-- Period monotonicity: if `a ∣ b` then `π(a) ∣ π(b)`. -/
private theorem lucasUPeriod_dvd_of_dvd_aux (params : LucasSequenceParams) (a b : ℕ)
    (h : a ∣ b) : lucasUPeriod params a ∣ lucasUPeriod params b := by
  rw [lucasUPeriod_dvd_iff]
  obtain ⟨hdvd, hnext⟩ :=
    (lucasUPeriod_dvd_iff params b (lucasUPeriod params b)).mp dvd_rfl
  exact ⟨dvd_trans (Int.natCast_dvd_natCast.mpr h) hdvd,
    dvd_trans (Int.natCast_dvd_natCast.mpr h) hnext⟩

/-- Period monotonicity for iterates: if `a ∣ b` then `π^t(a) ∣ π^t(b)`. -/
private theorem iter_period_mono (params : LucasSequenceParams) (a b : ℕ) (h : a ∣ b)
    (t : ℕ) :
    (lucasUPeriod params)^[t] a ∣ (lucasUPeriod params)^[t] b := by
  induction t with
  | zero => simpa only [Function.iterate_zero_apply] using h
  | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact lucasUPeriod_dvd_of_dvd_aux params _ _ ih

/-- If the orbit of `n` closes at step `k`, every orbit term equals one of the terms
`π^[j] n` with `j ≤ k`. -/
private theorem orbit_eq_of_closes (params : LucasSequenceParams) (n k : ℕ)
    (hclose : LucasPeriodOrbitCloses params n k) (t : ℕ) :
    ∃ j ≤ k, (lucasUPeriod params)^[t] n = (lucasUPeriod params)^[j] n := by
  obtain ⟨⟨j, hjk, hrep⟩, -⟩ := hclose
  induction t with
  | zero => exact ⟨0, Nat.zero_le k, rfl⟩
  | succ t ih =>
      obtain ⟨j', hj'k, hjeq⟩ := ih
      by_cases hj'lt : j' < k
      · refine ⟨j'.succ, hj'lt, ?_⟩
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hjeq]
      · have hkle : k ≤ j' := by omega
        have hj'eq : j' = k := le_antisymm hj'k hkle
        have hfold : (lucasUPeriod params) ((lucasUPeriod params)^[k] n) =
            (lucasUPeriod params)^[k + 1] n := by
          rw [← Nat.succ_eq_add_one, Function.iterate_succ_apply']
        refine ⟨j, hjk, ?_⟩
        rw [Function.iterate_succ_apply', hjeq, hj'eq, hfold]
        exact hrep

/-- The orbit index closes when some step does. -/
private theorem orbitIndex_closes_aux (params : LucasSequenceParams) (n : ℕ)
    (h : ∃ k, LucasPeriodOrbitCloses params n k) :
    LucasPeriodOrbitCloses params n (lucasPeriodOrbitIndex params n) := by
  obtain ⟨k, hk⟩ := h
  have hmem := Nat.sInf_mem (s := {k | LucasPeriodOrbitCloses params n k}) ⟨k, hk⟩
  exact hmem

/-- Every orbit term repeats a term up to the orbit index. -/
private theorem orbit_eq_le_index (params : LucasSequenceParams) (n : ℕ)
    (h : ∃ k, LucasPeriodOrbitCloses params n k) (t : ℕ) :
    ∃ j ≤ lucasPeriodOrbitIndex params n,
      (lucasUPeriod params)^[t] n = (lucasUPeriod params)^[j] n :=
  orbit_eq_of_closes params n _ (orbitIndex_closes_aux params n h) t

/-- Orbit terms up to the index divide the orbit lcm. -/
private theorem orbitTerm_dvd_orbitLcm_of_le (params : LucasSequenceParams) (n j : ℕ)
    (hj : j ≤ lucasPeriodOrbitIndex params n) :
    (lucasUPeriod params)^[j] n ∣ lucasPeriodOrbitLcm params n := by
  have hmem : j ∈ Finset.range (lucasPeriodOrbitIndex params n + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have h := Finset.dvd_lcm (f := fun i => (lucasUPeriod params)^[i] n) hmem
  simpa only [lucasPeriodOrbitLcm] using h

/-- `n` divides the orbit lcm. -/
private theorem dvd_orbitLcm_self (params : LucasSequenceParams) (n : ℕ) :
    n ∣ lucasPeriodOrbitLcm params n := by
  simpa only [Function.iterate_zero_apply] using
    orbitTerm_dvd_orbitLcm_of_le params n 0 (Nat.zero_le _)

/-- For `0 < n`, the orbit lcm is positive when the orbit closes. -/
private theorem orbitLcm_pos_aux (params : LucasSequenceParams) (n : ℕ) (hn : 0 < n)
    (hclose : ∃ k, LucasPeriodOrbitCloses params n k) :
    0 < lucasPeriodOrbitLcm params n := by
  have hleast :=
    ((isLeast_lucasPeriodSet_eq_lucasPeriodOrbitLcm params n hn).1 hclose).1
  simp only [Set.mem_ofPred_eq] at hleast
  have hS := hleast.2
  simp only [lucasPeriodSet, Set.mem_ofPred_eq] at hS
  exact hS.1

/-- Every orbit term divides the orbit lcm when the orbit closes. -/
private theorem orbitTerm_dvd_orbitLcm (params : LucasSequenceParams) (n : ℕ)
    (h : ∃ k, LucasPeriodOrbitCloses params n k) (t : ℕ) :
    (lucasUPeriod params)^[t] n ∣ lucasPeriodOrbitLcm params n := by
  obtain ⟨j, hj, hjeq⟩ := orbit_eq_le_index params n h t
  rw [hjeq]
  exact orbitTerm_dvd_orbitLcm_of_le params n j hj

/-- Every orbit term is coprime to `Q` when the orbit closes. -/
private theorem orbitTerm_coprime (params : LucasSequenceParams) (n : ℕ)
    (h : ∃ k, LucasPeriodOrbitCloses params n k) (t : ℕ) :
    IsCoprime (((lucasUPeriod params)^[t] n : ℕ) : ℤ) params.q := by
  obtain ⟨j, hj, hjeq⟩ := orbit_eq_le_index params n h t
  rw [hjeq]
  exact (orbitIndex_closes_aux params n h).2 j hj

/-- A bounded orbit with all terms coprime to `Q` closes. -/
private theorem closes_of_bounded_coprime (params : LucasSequenceParams) (g B : ℕ)
    (hle : ∀ t, (lucasUPeriod params)^[t] g ≤ B)
    (hcop : ∀ t, IsCoprime (((lucasUPeriod params)^[t] g : ℕ) : ℤ) params.q) :
    ∃ k, LucasPeriodOrbitCloses params g k := by
  have hmap : Set.MapsTo (fun a => (lucasUPeriod params)^[a] g)
      (↑(Finset.range (B + 2))) (↑(Finset.range (B + 1))) := by
    intro a _
    have hle' : (lucasUPeriod params)^[a] g < B + 1 := Nat.lt_succ_of_le (hle a)
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr hle')
  have hcard : (Finset.range (B + 1)).card < (Finset.range (B + 2)).card := by
    rw [Finset.card_range, Finset.card_range]
    omega
  obtain ⟨u, -, v, -, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmap
  rcases lt_or_gt_of_ne hne with huv | hvu
  · have h0v : 0 < v := lt_of_le_of_lt (Nat.zero_le u) huv
    have hcancel : v - 1 + 1 = v := by omega
    have hju : u ≤ v - 1 := by omega
    refine ⟨v - 1, ⟨u, hju, ?_⟩, fun i _ => hcop i⟩
    rw [hcancel]
    exact heq.symm
  · have h0u : 0 < u := lt_of_le_of_lt (Nat.zero_le v) hvu
    have hcancel : u - 1 + 1 = u := by omega
    have hjv : v ≤ u - 1 := by omega
    refine ⟨u - 1, ⟨v, hjv, ?_⟩, fun i _ => hcop i⟩
    rw [hcancel]
    exact heq

/-- The orbit lcm divides any common multiple of all orbit terms. -/
private theorem orbitLcm_dvd_of_forall_dvd (params : LucasSequenceParams) (g B : ℕ)
    (h : ∀ t, (lucasUPeriod params)^[t] g ∣ B) :
    lucasPeriodOrbitLcm params g ∣ B := by
  have hfin : (Finset.range (lucasPeriodOrbitIndex params g + 1)).lcm
      (fun i => (lucasUPeriod params)^[i] g) ∣ B := by
    apply Finset.lcm_dvd
    intro t _
    exact h t
  simpa only [lucasPeriodOrbitLcm] using hfin

/-- The period of an lcm divides the lcm of the periods. -/
private theorem period_lcm_dvd (params : LucasSequenceParams) (a b : ℕ) :
    lucasUPeriod params (Nat.lcm a b) ∣
      Nat.lcm (lucasUPeriod params a) (lucasUPeriod params b) := by
  rw [lucasUPeriod_dvd_iff]
  have haT : lucasUPeriod params a ∣
      Nat.lcm (lucasUPeriod params a) (lucasUPeriod params b) :=
    Nat.dvd_lcm_left _ _
  have hbT : lucasUPeriod params b ∣
      Nat.lcm (lucasUPeriod params a) (lucasUPeriod params b) :=
    Nat.dvd_lcm_right _ _
  have ha := (lucasUPeriod_dvd_iff params a _).mp haT
  have hb := (lucasUPeriod_dvd_iff params b _).mp hbT
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have hcast : (lcm ((a : ℕ) : ℤ) ((b : ℕ) : ℤ)) = ((Nat.lcm a b : ℕ) : ℤ) := by
    rw [← Int.coe_lcm, Int.lcm_def, Int.natAbs_natCast, Int.natAbs_natCast]
  have hU : ((Nat.lcm a b : ℕ) : ℤ) ∣
      lucasU params (Nat.lcm (lucasUPeriod params a) (lucasUPeriod params b)) := by
    rw [← hcast]
    exact lcm_dvd ha1 hb1
  have hU1 : ((Nat.lcm a b : ℕ) : ℤ) ∣
      lucasU params (Nat.lcm (lucasUPeriod params a) (lucasUPeriod params b) + 1) - 1 := by
    rw [← hcast]
    exact lcm_dvd ha2 hb2
  exact ⟨hU, hU1⟩

/-- Divisors of a closing modulus close, with dividing orbit lcms. -/
private theorem case_dvd (params : LucasSequenceParams) (m n : ℕ) (hn : 0 < n)
    (hclose : ∃ k, LucasPeriodOrbitCloses params n k) (hmn : m ∣ n) :
    (∃ k, LucasPeriodOrbitCloses params m k) ∧
      lucasPeriodOrbitLcm params m ∣ lucasPeriodOrbitLcm params n := by
  have hLpos : 0 < lucasPeriodOrbitLcm params n := orbitLcm_pos_aux params n hn hclose
  have hterm : ∀ t, (lucasUPeriod params)^[t] m ∣ lucasPeriodOrbitLcm params n := by
    intro t
    exact dvd_trans (iter_period_mono params m n hmn t)
      (orbitTerm_dvd_orbitLcm params n hclose t)
  have hle : ∀ t, (lucasUPeriod params)^[t] m ≤ lucasPeriodOrbitLcm params n := by
    intro t
    exact Nat.le_of_dvd hLpos (hterm t)
  have hcop : ∀ t, IsCoprime (((lucasUPeriod params)^[t] m : ℕ) : ℤ) params.q := by
    intro t
    exact (orbitTerm_coprime params n hclose t).of_isCoprime_of_dvd_left
      (Int.natCast_dvd_natCast.mpr (iter_period_mono params m n hmn t))
  exact ⟨closes_of_bounded_coprime params m _ hle hcop,
    orbitLcm_dvd_of_forall_dvd params m _ hterm⟩

/-- Divisors of period iterates close, with dividing orbit lcms. -/
private theorem case_iter_dvd (params : LucasSequenceParams) (n g i : ℕ) (hn : 0 < n)
    (hclose : ∃ k, LucasPeriodOrbitCloses params n k)
    (hgi : g ∣ (lucasUPeriod params)^[i] n) :
    (∃ k, LucasPeriodOrbitCloses params g k) ∧
      lucasPeriodOrbitLcm params g ∣ lucasPeriodOrbitLcm params n := by
  have hLpos : 0 < lucasPeriodOrbitLcm params n := orbitLcm_pos_aux params n hn hclose
  have hshift : ∀ t, (lucasUPeriod params)^[t] ((lucasUPeriod params)^[i] n) =
      (lucasUPeriod params)^[t + i] n := by
    intro t
    rw [Function.iterate_add_apply]
  have hdvd : ∀ t, (lucasUPeriod params)^[t] g ∣ (lucasUPeriod params)^[t + i] n := by
    intro t
    rw [← hshift t]
    exact iter_period_mono params g _ hgi t
  have hterm : ∀ t, (lucasUPeriod params)^[t] g ∣ lucasPeriodOrbitLcm params n := by
    intro t
    exact dvd_trans (hdvd t) (orbitTerm_dvd_orbitLcm params n hclose (t + i))
  have hle : ∀ t, (lucasUPeriod params)^[t] g ≤ lucasPeriodOrbitLcm params n := by
    intro t
    exact Nat.le_of_dvd hLpos (hterm t)
  have hcop : ∀ t, IsCoprime (((lucasUPeriod params)^[t] g : ℕ) : ℤ) params.q := by
    intro t
    exact (orbitTerm_coprime params n hclose (t + i)).of_isCoprime_of_dvd_left
      (Int.natCast_dvd_natCast.mpr (hdvd t))
  exact ⟨closes_of_bounded_coprime params g _ hle hcop,
    orbitLcm_dvd_of_forall_dvd params g _ hterm⟩

/-- The orbit of a coprime product is bounded by the lcm of the orbits. -/
private theorem iter_period_mul_le_lcm (params : LucasSequenceParams) (r s : ℕ)
    (hcop : Nat.Coprime r s) (t : ℕ) :
    (lucasUPeriod params)^[t] (r * s) ∣
      Nat.lcm ((lucasUPeriod params)^[t] r) ((lucasUPeriod params)^[t] s) := by
  induction t with
  | zero =>
      have h : r * s ∣ Nat.lcm r s := by rw [hcop.lcm_eq_mul]
      exact h
  | succ t ih =>
      have h1 := lucasUPeriod_dvd_of_dvd_aux params _ _ ih
      have h2 := period_lcm_dvd params ((lucasUPeriod params)^[t] r)
        ((lucasUPeriod params)^[t] s)
      have h3 := dvd_trans h1 h2
      simpa only [Function.iterate_succ_apply'] using h3

/-- The orbit lcm is multiplicative on coprime products. -/
private theorem case_coprime_mul (params : LucasSequenceParams) (r s : ℕ) (hr : 0 < r)
    (hs : 0 < s) (hcop : Nat.Coprime r s)
    (hcloser : ∃ k, LucasPeriodOrbitCloses params r k)
    (hcloses : ∃ k, LucasPeriodOrbitCloses params s k) :
    (∃ k, LucasPeriodOrbitCloses params (r * s) k) ∧
      lucasPeriodOrbitLcm params (r * s) =
        Nat.lcm (lucasPeriodOrbitLcm params r) (lucasPeriodOrbitLcm params s) := by
  have hLrpos : 0 < lucasPeriodOrbitLcm params r :=
    orbitLcm_pos_aux params r hr hcloser
  have hLspos : 0 < lucasPeriodOrbitLcm params s :=
    orbitLcm_pos_aux params s hs hcloses
  have hterm : ∀ t, (lucasUPeriod params)^[t] (r * s) ∣
      Nat.lcm (lucasPeriodOrbitLcm params r) (lucasPeriodOrbitLcm params s) := by
    intro t
    exact dvd_trans (iter_period_mul_le_lcm params r s hcop t)
      (lcm_dvd_lcm (orbitTerm_dvd_orbitLcm params r hcloser t)
        (orbitTerm_dvd_orbitLcm params s hcloses t))
  have hle : ∀ t, (lucasUPeriod params)^[t] (r * s) ≤
      lucasPeriodOrbitLcm params r * lucasPeriodOrbitLcm params s := by
    intro t
    exact Nat.le_of_dvd (Nat.mul_pos hLrpos hLspos)
      (dvd_trans (hterm t) (Nat.lcm_dvd_mul _ _))
  have hcop' : ∀ t, IsCoprime (((lucasUPeriod params)^[t] (r * s) : ℕ) : ℤ)
      params.q := by
    intro t
    have hprod : IsCoprime ((((lucasUPeriod params)^[t] r : ℕ) : ℤ) *
        (((lucasUPeriod params)^[t] s : ℕ) : ℤ)) params.q :=
      IsCoprime.mul_left (orbitTerm_coprime params r hcloser t)
        (orbitTerm_coprime params s hcloses t)
    have hdvd : (((lucasUPeriod params)^[t] (r * s) : ℕ) : ℤ) ∣
        ((((lucasUPeriod params)^[t] r : ℕ) : ℤ) *
          (((lucasUPeriod params)^[t] s : ℕ) : ℤ)) := by
      have h1 : (lucasUPeriod params)^[t] (r * s) ∣
          ((lucasUPeriod params)^[t] r) * ((lucasUPeriod params)^[t] s) :=
        dvd_trans (iter_period_mul_le_lcm params r s hcop t) (Nat.lcm_dvd_mul _ _)
      have h2 := Int.natCast_dvd_natCast.mpr h1
      simpa only [Nat.cast_mul] using h2
    exact hprod.of_isCoprime_of_dvd_left hdvd
  have hex : ∃ k, LucasPeriodOrbitCloses params (r * s) k :=
    closes_of_bounded_coprime params (r * s) _ hle hcop'
  have hrspos : 0 < r * s := Nat.mul_pos hr hs
  have hLr : lucasPeriodOrbitLcm params r ∣ lucasPeriodOrbitLcm params (r * s) :=
    (case_dvd params r (r * s) hrspos hex (Nat.dvd_mul_right r s)).2
  have hLs : lucasPeriodOrbitLcm params s ∣ lucasPeriodOrbitLcm params (r * s) :=
    (case_dvd params s (r * s) hrspos hex (Nat.dvd_mul_left s r)).2
  have hle2 := Nat.lcm_dvd hLr hLs
  have hge2 : lucasPeriodOrbitLcm params (r * s) ∣
      Nat.lcm (lucasPeriodOrbitLcm params r) (lucasPeriodOrbitLcm params s) :=
    orbitLcm_dvd_of_forall_dvd params (r * s) _ hterm
  exact ⟨hex, Nat.dvd_antisymm hge2 hle2⟩

/-- Members of the period set close. -/
private theorem closes_of_mem_periodSet (params : LucasSequenceParams) (n : ℕ)
    (hn : n ∈ lucasPeriodSet params) : ∃ k, LucasPeriodOrbitCloses params n k := by
  simp only [lucasPeriodSet, Set.mem_ofPred_eq] at hn
  obtain ⟨hnpos, hncop, hnper⟩ := hn
  have hterm : ∀ t, (lucasUPeriod params)^[t] n ∣ n := by
    intro t
    induction t with
    | zero => exact dvd_rfl
    | succ t ih =>
        have h1 := lucasUPeriod_dvd_of_dvd_aux params _ _ ih
        have h2 := dvd_trans h1 hnper
        simpa only [Function.iterate_succ_apply'] using h2
  have hle : ∀ t, (lucasUPeriod params)^[t] n ≤ n := by
    intro t
    exact Nat.le_of_dvd hnpos (hterm t)
  have hcop : ∀ t, IsCoprime (((lucasUPeriod params)^[t] n : ℕ) : ℤ) params.q := by
    intro t
    exact hncop.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr (hterm t))
  exact closes_of_bounded_coprime params n n hle hcop

/-- The lcm of a prime power with `L(p)` lies in the period set. -/
private theorem lcm_prime_pow_orbitLcm_mem_periodSet (params : LucasSequenceParams)
    (p i : ℕ) (hp : p.Prime)
    (hcp : ∃ k, LucasPeriodOrbitCloses params p k) :
    Nat.lcm (p ^ i) (lucasPeriodOrbitLcm params p) ∈ lucasPeriodSet params := by
  have hpos : 0 < p := hp.pos
  have hLpos : 0 < lucasPeriodOrbitLcm params p :=
    orbitLcm_pos_aux params p hpos hcp
  have hleast :=
    ((isLeast_lucasPeriodSet_eq_lucasPeriodOrbitLcm params p hpos).1 hcp).1
  simp only [Set.mem_ofPred_eq] at hleast
  have hLmem := hleast.2
  set d := Nat.gcd (p ^ i) (lucasPeriodOrbitLcm params p) with hd
  set m := (p ^ i) / d with hm
  have hpi_pos : 0 < p ^ i := pow_pos hpos i
  have hdvd_left : d ∣ p ^ i := Nat.gcd_dvd_left _ _
  have hdvd_right : d ∣ lucasPeriodOrbitLcm params p := Nat.gcd_dvd_right _ _
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd_left hpi_pos
  have hdiv : m * d = p ^ i := Nat.div_mul_cancel hdvd_left
  have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd hpi_pos hdvd_left) hdpos
  have hmdvd : m ∣ p ^ i := ⟨d, hdiv.symm⟩
  have hmul := mul_mem_lucasPeriodSet_of_primeFactors params m
    (lucasPeriodOrbitLcm params p) hmpos hLmem (by
      intro ℓ hℓ hℓm
      have hli : ℓ ∣ p ^ i := dvd_trans hℓm hmdvd
      have hlp : ℓ ∣ p := Nat.Prime.dvd_of_dvd_pow hℓ hli
      have heq : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ hp).mp hlp
      rw [heq]
      exact dvd_orbitLcm_self params p)
  have hmem : m * lucasPeriodOrbitLcm params p ∈ lucasPeriodSet params := hmul.1
  have hgcd : d * Nat.lcm (p ^ i) (lucasPeriodOrbitLcm params p) =
      (p ^ i) * lucasPeriodOrbitLcm params p :=
    Nat.gcd_mul_lcm _ _
  have hmul2 : m * lucasPeriodOrbitLcm params p * d =
      (p ^ i) * lucasPeriodOrbitLcm params p := by
    rw [mul_assoc, mul_comm (lucasPeriodOrbitLcm params p) d, ← mul_assoc, hdiv]
  have hfin : m * lucasPeriodOrbitLcm params p * d =
      Nat.lcm (p ^ i) (lucasPeriodOrbitLcm params p) * d := by
    rw [hmul2, ← hgcd, mul_comm]
  have hMeq : m * lucasPeriodOrbitLcm params p =
      Nat.lcm (p ^ i) (lucasPeriodOrbitLcm params p) :=
    mul_right_cancel₀ (ne_of_gt hdpos) hfin
  rw [← hMeq]
  exact hmem

/-- Prime powers close with `L(p^i) = lcm (p^i) (L(p))`. -/
private theorem case_prime_pow (params : LucasSequenceParams) (p i : ℕ) (hp : p.Prime)
    (hi : 1 ≤ i) (hcp : ∃ k, LucasPeriodOrbitCloses params p k) :
    (∃ k, LucasPeriodOrbitCloses params (p ^ i) k) ∧
      lucasPeriodOrbitLcm params (p ^ i) =
        Nat.lcm (p ^ i) (lucasPeriodOrbitLcm params p) := by
  have hMmem : Nat.lcm (p ^ i) (lucasPeriodOrbitLcm params p) ∈ lucasPeriodSet params :=
    lcm_prime_pow_orbitLcm_mem_periodSet params p i hp hcp
  have hexM : ∃ k, LucasPeriodOrbitCloses params
      (Nat.lcm (p ^ i) (lucasPeriodOrbitLcm params p)) k :=
    closes_of_mem_periodSet params _ hMmem
  have hpos : 0 < p := hp.pos
  have hLpos : 0 < lucasPeriodOrbitLcm params p :=
    orbitLcm_pos_aux params p hpos hcp
  have hMpos : 0 < Nat.lcm (p ^ i) (lucasPeriodOrbitLcm params p) :=
    lt_of_lt_of_le hLpos (Nat.le_lcm_right _ (pow_pos hpos i))
  have hex : ∃ k, LucasPeriodOrbitCloses params (p ^ i) k :=
    (case_dvd params (p ^ i) _ hMpos hexM (Nat.dvd_lcm_left _ _)).1
  have hle1 : Nat.lcm (p ^ i) (lucasPeriodOrbitLcm params p) ∣
      lucasPeriodOrbitLcm params (p ^ i) := by
    have hpi : p ^ i ∣ lucasPeriodOrbitLcm params (p ^ i) :=
      dvd_orbitLcm_self params _
    have hpL : lucasPeriodOrbitLcm params p ∣ lucasPeriodOrbitLcm params (p ^ i) := by
      have hppow : p ∣ p ^ i := dvd_pow_self p (by omega)
      exact (case_dvd params p (p ^ i) (pow_pos hpos i) hex hppow).2
    exact Nat.lcm_dvd hpi hpL
  have hleast :=
    ((isLeast_lucasPeriodSet_eq_lucasPeriodOrbitLcm params (p ^ i)
      (pow_pos hpos i)).1 hex).2
  have hmemlcm : Nat.lcm (p ^ i) (lucasPeriodOrbitLcm params p) ∈
      {x | p ^ i ∣ x ∧ x ∈ lucasPeriodSet params} :=
    ⟨Nat.dvd_lcm_left _ _, hMmem⟩
  have hle2 : lucasPeriodOrbitLcm params (p ^ i) ≤
      Nat.lcm (p ^ i) (lucasPeriodOrbitLcm params p) :=
    hleast hmemlcm
  have hLpos2 : 0 < lucasPeriodOrbitLcm params (p ^ i) :=
    orbitLcm_pos_aux params (p ^ i) (pow_pos hpos i) hex
  have hge : Nat.lcm (p ^ i) (lucasPeriodOrbitLcm params p) ≤
      lucasPeriodOrbitLcm params (p ^ i) :=
    Nat.le_of_dvd hLpos2 hle1
  exact ⟨hex, le_antisymm hle2 hge⟩

/-- **Divisibility and multiplicativity of the orbit lcm.** Let $P$ and $Q \ne 0$ be integers and
$U$ the Lucas sequence given by $U_0 = 0$, $U_1 = 1$ and $U_{k+2} = P U_{k+1} - Q U_k$. Let
$\pi_U(m)$ be the period of $U$ modulo $m$ and $\pi_U^i$ its $i$-th iterate, with
$\pi_U^0(m) = m$. Say that $\omega(m)$ exists if the period orbit of $m$ closes at some step $k$,
meaning that $\pi_U^i(m)$ is coprime to $Q$ for all $i \le k$ and $\pi_U^{k+1}(m) = \pi_U^j(m)$
for some $j \le k$; then $\omega(m)$ is the least such $k$ and
$L(m) = \operatorname{lcm}(\pi_U^0(m), \dots, \pi_U^{\omega(m)}(m))$. Then:
(i) if $n > 0$, $\omega(n)$ exists and $m \mid n$, then $\omega(m)$ exists and $L(m) \mid L(n)$;
(ii) if $n > 0$, $g > 0$, $\omega(n)$ exists and $g \mid \pi_U^i(n)$ for some $i$, then
$\omega(g)$ exists and $L(g) \mid L(n)$;
(iii) if $r, s > 0$ are coprime and $\omega(r)$ and $\omega(s)$ exist, then $\omega(rs)$ exists
and $L(rs) = \operatorname{lcm}(L(r), L(s))$;
(iv) if $p$ is prime, $i \ge 1$ and $\omega(p)$ exists, then $\omega(p^i)$ exists and
$L(p^i) = \operatorname{lcm}(p^i, L(p))$.

In the paper's notation $b = -Q$. The coprimality to $b$ of $n$, $r$, $s$ and $p$ is part of the
existence of $\omega$; the existence of $\omega(g)$ in (ii) and of $\omega(rs)$ in (iii) is
implicit in the paper's statements about $L(g)$ and $L(rs)$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Corollary 2.4
(`integers-2024-A36-cor-2-4`). -/
public theorem lucasPeriodOrbitLcm_dvd_of_dvd (params : LucasSequenceParams) :
    (∀ m n : ℕ, 0 < n → (∃ k, LucasPeriodOrbitCloses params n k) → m ∣ n →
      (∃ k, LucasPeriodOrbitCloses params m k) ∧
        lucasPeriodOrbitLcm params m ∣ lucasPeriodOrbitLcm params n) ∧
    (∀ n g i : ℕ, 0 < n → 0 < g → (∃ k, LucasPeriodOrbitCloses params n k) →
      g ∣ (lucasUPeriod params)^[i] n →
      (∃ k, LucasPeriodOrbitCloses params g k) ∧
        lucasPeriodOrbitLcm params g ∣ lucasPeriodOrbitLcm params n) ∧
    (∀ r s : ℕ, 0 < r → 0 < s → Nat.Coprime r s → (∃ k, LucasPeriodOrbitCloses params r k) →
      (∃ k, LucasPeriodOrbitCloses params s k) →
      (∃ k, LucasPeriodOrbitCloses params (r * s) k) ∧
        lucasPeriodOrbitLcm params (r * s) =
          Nat.lcm (lucasPeriodOrbitLcm params r) (lucasPeriodOrbitLcm params s)) ∧
    ∀ p i : ℕ, p.Prime → 1 ≤ i → (∃ k, LucasPeriodOrbitCloses params p k) →
      (∃ k, LucasPeriodOrbitCloses params (p ^ i) k) ∧
        lucasPeriodOrbitLcm params (p ^ i) = Nat.lcm (p ^ i) (lucasPeriodOrbitLcm params p)
    := by
  refine ⟨fun m n hn hc hmn => case_dvd params m n hn hc hmn,
    fun n g i hn _ hc hgi => case_iter_dvd params n g i hn hc hgi,
    fun r s hr hs hcop hcr hcs => case_coprime_mul params r s hr hs hcop hcr hcs,
    fun p i hp hi hcp => case_prime_pow params p i hp hi hcp⟩

end

end MetaMathlibExt
