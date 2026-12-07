/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Nat.Factorization.LCM
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Tactic

/-!
# LCMs of rising factorial blocks

This file formalizes the elementary identity

  lcm_{1 ≤ k ≤ N} k (k+1) ... (k+r-1)
    = (r-1)! * lcm_{r ≤ m ≤ N+r-1} m.

The proof below is organized around prime factorizations.  The central
binomial divisibility lemma is stated separately because it is a useful
fixed-column lcm fact in its own right.
-/

@[expose] public section

open Finset Nat

namespace Nat.RisingFactorialLCM

/-- The lcm of the first `N` rising factorial blocks of length `r`. -/
def risingLCM (r N : ℕ) : ℕ :=
  (Finset.Icc 1 N).lcm fun k => k.ascFactorial r

/-- The lcm of the `N` rising factorial blocks of length `r` starting at
`a, a+1, ..., a+N-1` (`1` when `N = 0`). -/
def shiftedRisingLCM (a r N : ℕ) : ℕ :=
  (Finset.Ico a (a + N)).lcm fun k => k.ascFactorial r

/-- The lcm of the interval `a,a+1,...,b`. -/
def intervalLCM (a b : ℕ) : ℕ :=
  (Finset.Icc a b).lcm id

/-- The lcm of the `N` integers `r,r+1,...,N+r-1` (`1` when `N = 0`). -/
def tailLCM (r N : ℕ) : ℕ :=
  (Finset.Ico r (r + N)).lcm id

private lemma Ico_add_eq_Icc {a N : ℕ} (hN : 0 < N) :
    Finset.Ico a (a + N) = Finset.Icc a (a + N - 1) := by
  ext x
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

/-- For `N ≥ 1`, `shiftedRisingLCM` is the lcm over the closed interval `[a, a+N-1]`. -/
theorem shiftedRisingLCM_eq_Icc {a r N : ℕ} (hN : 0 < N) :
    shiftedRisingLCM a r N = (Finset.Icc a (a + N - 1)).lcm fun k => k.ascFactorial r := by
  rw [shiftedRisingLCM, Ico_add_eq_Icc hN]

/-- For `N ≥ 1`, `tailLCM r N = intervalLCM r (N + r - 1)`. -/
theorem tailLCM_eq_intervalLCM {r N : ℕ} (hN : 0 < N) :
    tailLCM r N = intervalLCM r (N + r - 1) := by
  rw [tailLCM, intervalLCM, Ico_add_eq_Icc hN, show r + N - 1 = N + r - 1 by omega]

/-- The lcm of a fixed column of Pascal's triangle over `r ≤ m ≤ M`. -/
def columnChooseLCM (r M : ℕ) : ℕ :=
  (Finset.Icc r M).lcm fun m => m.choose r

private lemma finset_lcm_ne_zero {α : Type*} {s : Finset α} {f : α → ℕ}
    (h : ∀ x ∈ s, f x ≠ 0) : s.lcm f ≠ 0 := by
  simpa [Finset.lcm_ne_zero_iff] using h

private lemma factorization_tailLCM (p r m : ℕ) (hr : 0 < r) :
    ((Finset.Icc r m).lcm id).factorization p =
      (Finset.Icc r m).sup fun x => x.factorization p := by
  classical
  refine Finset.factorization_lcm (s := (Finset.Icc r m)) (f := id) (p := p) ?_
  intro x hx
  exact Nat.ne_of_gt (hr.trans_le (Finset.mem_Icc.mp hx).1)

private lemma carry_index_has_interval_multiple {p r m i : ℕ}
    (hp : p.Prime) (hrm : r ≤ m)
    (hcarry : p ^ i ≤ r % p ^ i + (m - r) % p ^ i) :
    ∃ t ∈ Finset.Icc r m, p ^ i ∣ t := by
  have hdpos : 0 < p ^ i := pow_pos hp.pos i
  let d := p ^ i
  let a := r / d
  let b := (m - r) / d
  let u := r % d
  let v := (m - r) % d
  refine ⟨(a + 1) * d, ?_, ?_⟩
  · have hrdecomp : r = d * a + u := (Nat.div_add_mod r d).symm
    have hsdecomp : m - r = d * b + v := (Nat.div_add_mod (m - r) d).symm
    have hm : m = r + (m - r) := (Nat.add_sub_of_le hrm).symm
    have hu : u < d := Nat.mod_lt r hdpos
    have hv : v < d := Nat.mod_lt (m - r) hdpos
    have hc : d ≤ u + v := hcarry
    rw [Finset.mem_Icc]
    constructor
    · rw [hrdecomp]
      nlinarith
    · have hmfull : m = (d * a + u) + (d * b + v) := by
        calc
          m = r + (m - r) := hm
          _ = r + (d * b + v) := by rw [hsdecomp]
          _ = (d * a + u) + (d * b + v) := by rw [hrdecomp]
      rw [hmfull]
      nlinarith
  · exact ⟨a + 1, by rw [mul_comm]⟩

private lemma interval_has_multiple_of_le_length {d s r : ℕ}
    (hd : 0 < d) (hs : 0 < s) (hdr : d ≤ r) :
    ∃ t ∈ Finset.Icc s (s + r - 1), d ∣ t := by
  by_cases hmod : s % d = 0
  · refine ⟨s, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      constructor <;> omega
    · exact Nat.dvd_of_mod_eq_zero hmod
  · let a := s / d
    let u := s % d
    refine ⟨(a + 1) * d, ?_, ?_⟩
    · have hsdecomp : s = d * a + u := (Nat.div_add_mod s d).symm
      have hu_pos : 0 < u := Nat.pos_of_ne_zero hmod
      have hu_lt : u < d := Nat.mod_lt s hd
      rw [Finset.mem_Icc]
      constructor
      · rw [hsdecomp]
        nlinarith
      · rw [hsdecomp]
        have hle_tail : d ≤ u + r - 1 := by omega
        calc
          (a + 1) * d = d * a + d := by ring
          _ ≤ d * a + (u + r - 1) := Nat.add_le_add_left hle_tail (d * a)
          _ = d * a + u + r - 1 := by omega
    · exact ⟨a + 1, by rw [mul_comm]⟩

private lemma carry_index_has_shifted_interval_multiple {p r s i : ℕ}
    (hp : p.Prime) (hs : 0 < s)
    (hcarry : p ^ i ≤ r % p ^ i + (s - 1) % p ^ i) :
    ∃ t ∈ Finset.Icc s (s + r - 1), p ^ i ∣ t := by
  have hdpos : 0 < p ^ i := pow_pos hp.pos i
  let d := p ^ i
  let a := (s - 1) / d
  let b := r / d
  let u := (s - 1) % d
  let v := r % d
  refine ⟨(a + 1) * d, ?_, ?_⟩
  · have hsdecomp : s - 1 = d * a + u := (Nat.div_add_mod (s - 1) d).symm
    have hrdecomp : r = d * b + v := (Nat.div_add_mod r d).symm
    have hsfull : s = d * a + u + 1 := by omega
    have hu : u < d := Nat.mod_lt (s - 1) hdpos
    have hv : v < d := Nat.mod_lt r hdpos
    have hc : d ≤ u + v := by simpa [d, u, v, add_comm] using hcarry
    rw [Finset.mem_Icc]
    constructor
    · rw [hsfull]
      nlinarith
    · have hend : s + r - 1 = (d * a + u) + (d * b + v) := by
        omega
      rw [hend]
      nlinarith
  · exact ⟨a + 1, by rw [mul_comm]⟩

private lemma r_mul_choose_factorization_le_interval_sup {p r m : ℕ}
    (hp : p.Prime) (hr : 0 < r) (hrm : r ≤ m) :
    (r * m.choose r).factorization p ≤
      (Finset.Icc r m).sup fun x => x.factorization p := by
  classical
  let H := (Finset.Icc r m).sup fun x => x.factorization p
  let D : Finset ℕ := {i ∈ Finset.Ico 1 r | p ^ i ∣ r}
  let C : Finset ℕ :=
    {i ∈ Finset.Ico 1 (m + 1) | p ^ i ≤ r % p ^ i + (m - r) % p ^ i}
  have hmpos : 0 < m := hr.trans_le hrm
  have hchoose_ne : m.choose r ≠ 0 := Nat.choose_ne_zero hrm
  have hmul :
      (r * m.choose r).factorization p =
        r.factorization p + (m.choose r).factorization p := by
    rw [Nat.factorization_mul hr.ne' hchoose_ne]
    rfl
  have hDcard : D.card = r.factorization p := by
    simp [D, Nat.factorization_eq_card_pow_dvd r hp]
  have hlog : Nat.log p m < m + 1 :=
    (Nat.log_lt_self p hmpos.ne').trans (Nat.lt_succ_self m)
  have hCcard : C.card = (m.choose r).factorization p := by
    rw [Nat.factorization_choose hp hrm hlog]
  have hdisj : Disjoint D C := by
    rw [Finset.disjoint_left]
    intro i hiD hiC
    rcases Finset.mem_filter.mp hiD with ⟨hiDIco, hDdvd⟩
    rcases Finset.mem_filter.mp hiC with ⟨hiCIco, hCcarry⟩
    have hdpos : 0 < p ^ i := pow_pos hp.pos i
    have hmodr : r % p ^ i = 0 := Nat.mod_eq_zero_of_dvd hDdvd
    have hmodlt : (m - r) % p ^ i < p ^ i := Nat.mod_lt _ hdpos
    rw [hmodr, zero_add] at hCcarry
    exact (not_le_of_gt hmodlt) hCcarry
  have hsubset : D ∪ C ⊆ Finset.Icc 1 H := by
    intro i hi
    rw [Finset.mem_union] at hi
    rw [Finset.mem_Icc]
    constructor
    · rcases hi with hiD | hiC
      · exact (Finset.mem_Ico.mp (Finset.mem_filter.mp hiD).1).1
      · exact (Finset.mem_Ico.mp (Finset.mem_filter.mp hiC).1).1
    · rcases hi with hiD | hiC
      · have hiD' : i ∈ D := hiD
        rcases Finset.mem_filter.mp hiD' with ⟨hiDIco, hDdvd⟩
        have hir : i ≤ r.factorization p :=
          (hp.pow_dvd_iff_le_factorization hr.ne').mp hDdvd
        have hrmem : r ∈ Finset.Icc r m := by simp [hrm]
        exact hir.trans (Finset.le_sup (s := Finset.Icc r m)
          (f := fun x => x.factorization p) hrmem)
      · have hiC' : i ∈ C := hiC
        rcases Finset.mem_filter.mp hiC' with ⟨hiCIco, hCcarry⟩
        obtain ⟨t, htmem, hdiv⟩ :=
          carry_index_has_interval_multiple hp hrm hCcarry
        have htpos : t ≠ 0 := Nat.ne_of_gt (hr.trans_le (Finset.mem_Icc.mp htmem).1)
        have hit : i ≤ t.factorization p :=
          (hp.pow_dvd_iff_le_factorization htpos).mp hdiv
        exact hit.trans (Finset.le_sup (s := Finset.Icc r m)
          (f := fun x => x.factorization p) htmem)
  calc
    (r * m.choose r).factorization p
        = D.card + C.card := by rw [hmul, hDcard, hCcard]
    _ = (D ∪ C).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (Finset.Icc 1 H).card := Finset.card_le_card hsubset
    _ = H := by simp

private lemma r_mul_choose_factorization_le_shifted_interval_sup {p r s : ℕ}
    (hp : p.Prime) (hr : 0 < r) (hs : 0 < s) :
    (r * (s + r - 1).choose r).factorization p ≤
      (Finset.Icc s (s + r - 1)).sup fun x => x.factorization p := by
  classical
  let m := s + r - 1
  let H := (Finset.Icc s m).sup fun x => x.factorization p
  let D : Finset ℕ := {i ∈ Finset.Ico 1 r | p ^ i ∣ r}
  let C : Finset ℕ :=
    {i ∈ Finset.Ico 1 (m + 1) | p ^ i ≤ r % p ^ i + (s - 1) % p ^ i}
  have hrm : r ≤ m := by dsimp [m]; omega
  have hmpos : 0 < m := hr.trans_le hrm
  have hchoose_ne : m.choose r ≠ 0 := Nat.choose_ne_zero hrm
  have hmul :
      (r * m.choose r).factorization p =
        r.factorization p + (m.choose r).factorization p := by
    rw [Nat.factorization_mul hr.ne' hchoose_ne]
    rfl
  have hDcard : D.card = r.factorization p := by
    simp [D, Nat.factorization_eq_card_pow_dvd r hp]
  have hlog : Nat.log p m < m + 1 :=
    (Nat.log_lt_self p hmpos.ne').trans (Nat.lt_succ_self m)
  have hCcard : C.card = (m.choose r).factorization p := by
    have hsub : m - r = s - 1 := by dsimp [m]; omega
    rw [Nat.factorization_choose hp hrm hlog]
    simp [C, hsub, add_comm]
  have hdisj : Disjoint D C := by
    rw [Finset.disjoint_left]
    intro i hiD hiC
    rcases Finset.mem_filter.mp hiD with ⟨hiDIco, hDdvd⟩
    rcases Finset.mem_filter.mp hiC with ⟨hiCIco, hCcarry⟩
    have hdpos : 0 < p ^ i := pow_pos hp.pos i
    have hmodr : r % p ^ i = 0 := Nat.mod_eq_zero_of_dvd hDdvd
    have hmodlt : (s - 1) % p ^ i < p ^ i := Nat.mod_lt _ hdpos
    rw [hmodr, zero_add] at hCcarry
    exact (not_le_of_gt hmodlt) hCcarry
  have hsubset : D ∪ C ⊆ Finset.Icc 1 H := by
    intro i hi
    rw [Finset.mem_union] at hi
    rw [Finset.mem_Icc]
    constructor
    · rcases hi with hiD | hiC
      · exact (Finset.mem_Ico.mp (Finset.mem_filter.mp hiD).1).1
      · exact (Finset.mem_Ico.mp (Finset.mem_filter.mp hiC).1).1
    · rcases hi with hiD | hiC
      · have hiD' : i ∈ D := hiD
        rcases Finset.mem_filter.mp hiD' with ⟨hiDIco, hDdvd⟩
        have hdvd_le : p ^ i ≤ r := Nat.le_of_dvd hr hDdvd
        obtain ⟨t, htmem, hdiv⟩ :=
          interval_has_multiple_of_le_length (pow_pos hp.pos i) hs hdvd_le
        have htpos : t ≠ 0 := Nat.ne_of_gt (hs.trans_le (Finset.mem_Icc.mp htmem).1)
        have hit : i ≤ t.factorization p :=
          (hp.pow_dvd_iff_le_factorization htpos).mp hdiv
        exact hit.trans (Finset.le_sup (s := Finset.Icc s m)
          (f := fun x => x.factorization p) htmem)
      · have hiC' : i ∈ C := hiC
        rcases Finset.mem_filter.mp hiC' with ⟨hiCIco, hCcarry⟩
        obtain ⟨t, htmem, hdiv⟩ :=
          carry_index_has_shifted_interval_multiple hp hs hCcarry
        have htpos : t ≠ 0 := Nat.ne_of_gt (hs.trans_le (Finset.mem_Icc.mp htmem).1)
        have hit : i ≤ t.factorization p :=
          (hp.pow_dvd_iff_le_factorization htpos).mp hdiv
        exact hit.trans (Finset.le_sup (s := Finset.Icc s m)
          (f := fun x => x.factorization p) htmem)
  calc
    (r * (s + r - 1).choose r).factorization p
        = (r * m.choose r).factorization p := by dsimp [m]
    _ = D.card + C.card := by rw [hmul, hDcard, hCcard]
    _ = (D ∪ C).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (Finset.Icc 1 H).card := Finset.card_le_card hsubset
    _ = H := by simp

private lemma ascFactorial_factorization_le (p r N k : ℕ)
    (hp : p.Prime) (hr : 0 < r) (hk : k ∈ Finset.Icc 1 N) :
    (k.ascFactorial r).factorization p ≤
      (r - 1).factorial.factorization p +
        (Finset.Icc r (N + r - 1)).sup fun x => x.factorization p := by
  classical
  let m := k + r - 1
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
  have hrm : r ≤ m := by
    dsimp [m]
    omega
  have hmM : m ≤ N + r - 1 := by
    dsimp [m]
    omega
  have hchoose_ne : m.choose r ≠ 0 := Nat.choose_ne_zero hrm
  have hmul_ne : r * m.choose r ≠ 0 := mul_ne_zero hr.ne' hchoose_ne
  have hfact_ne : (r - 1).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hblock :
      k.ascFactorial r = (r - 1).factorial * (r * m.choose r) := by
    dsimp [m]
    rw [Nat.ascFactorial_eq_factorial_mul_choose']
    have hrfact : r.factorial = (r - 1).factorial * r := by
      cases r with
      | zero => cases hr
      | succ s =>
          simp [Nat.factorial, Nat.mul_comm]
    rw [hrfact]
    ring
  rw [hblock, Nat.factorization_mul hfact_ne hmul_ne]
  change (r - 1).factorial.factorization p + (r * m.choose r).factorization p ≤
    (r - 1).factorial.factorization p +
      (Finset.Icc r (N + r - 1)).sup (fun x => x.factorization p)
  exact Nat.add_le_add le_rfl
    ((r_mul_choose_factorization_le_interval_sup hp hr hrm).trans
      (Finset.sup_le fun x hx =>
        Finset.le_sup (s := Finset.Icc r (N + r - 1))
          (f := fun y => y.factorization p)
          (by
            rw [Finset.mem_Icc] at hx ⊢
            exact ⟨hx.1, hx.2.trans hmM⟩)))

private lemma ascFactorial_factorization_le_local_interval (p r s : ℕ)
    (hp : p.Prime) (hr : 0 < r) (hs : 0 < s) :
    (s.ascFactorial r).factorization p ≤
      (r - 1).factorial.factorization p +
        (intervalLCM s (s + r - 1)).factorization p := by
  classical
  let m := s + r - 1
  have hrm : r ≤ m := by dsimp [m]; omega
  have hchoose_ne : m.choose r ≠ 0 := Nat.choose_ne_zero hrm
  have hmul_ne : r * m.choose r ≠ 0 := mul_ne_zero hr.ne' hchoose_ne
  have hfact_ne : (r - 1).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hblock :
      s.ascFactorial r = (r - 1).factorial * (r * m.choose r) := by
    dsimp [m]
    rw [Nat.ascFactorial_eq_factorial_mul_choose']
    have hrfact : r.factorial = (r - 1).factorial * r := by
      cases r with
      | zero => cases hr
      | succ r =>
          simp [Nat.factorial, Nat.mul_comm]
    rw [hrfact]
    ring
  rw [hblock, Nat.factorization_mul hfact_ne hmul_ne]
  rw [intervalLCM, factorization_tailLCM p s (s + r - 1) hs]
  change (r - 1).factorial.factorization p + (r * m.choose r).factorization p ≤
    (r - 1).factorial.factorization p +
      (Finset.Icc s (s + r - 1)).sup (fun x => x.factorization p)
  exact Nat.add_le_add le_rfl
    (by
      simpa [m] using r_mul_choose_factorization_le_shifted_interval_sup
        (p := p) (r := r) (s := s) hp hr hs)

/-- A single rising block divides `(r-1)!` times the lcm of the interval it covers. -/
theorem ascFactorial_dvd_factorial_mul_intervalLCM (s r : ℕ)
    (hs : 0 < s) (hr : 0 < r) :
    s.ascFactorial r ∣ (r - 1).factorial * intervalLCM s (s + r - 1) := by
  classical
  have hblock_ne : s.ascFactorial r ≠ 0 := by
    rw [← Nat.succ_pred_eq_of_pos hs]
    exact Nat.ne_of_gt (Nat.ascFactorial_pos (s - 1) r)
  have hfact_ne : (r - 1).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hinterval_ne : intervalLCM s (s + r - 1) ≠ 0 := by
    dsimp [intervalLCM]
    refine finset_lcm_ne_zero ?_
    intro x hx
    exact Nat.ne_of_gt (hs.trans_le (Finset.mem_Icc.mp hx).1)
  refine (Nat.factorization_le_iff_dvd hblock_ne
    (mul_ne_zero hfact_ne hinterval_ne)).mp ?_
  intro p
  rw [Nat.factorization_mul hfact_ne hinterval_ne]
  by_cases hp : p.Prime
  · exact ascFactorial_factorization_le_local_interval p r s hp hr hs
  · simp [Nat.factorization_eq_zero_of_not_prime, hp]

private lemma factorial_mul_endpoint_dvd_ascFactorial (r m : ℕ)
    (hr : 0 < r) (hrm : r ≤ m) :
    (r - 1).factorial * m ∣ ((m - r + 1)).ascFactorial r := by
  have hpred : r = (r - 1).succ := by omega
  have hend : m - r + 1 + (r - 1) = m := by omega
  have hdiv : (r - 1).factorial ∣ (m - r + 1).ascFactorial (r - 1) :=
    Nat.factorial_dvd_ascFactorial _ _
  rw [show (m - r + 1).ascFactorial r =
      (m - r + 1).ascFactorial (r - 1).succ by
        exact congrArg ((m - r + 1).ascFactorial) hpred]
  rw [Nat.ascFactorial_succ, hend, mul_comm m]
  exact mul_dvd_mul hdiv dvd_rfl

private lemma factorial_mul_startpoint_dvd_ascFactorial (r k : ℕ) (hr : 0 < r) :
    (r - 1).factorial * k ∣ k.ascFactorial r := by
  have hpred : r = (r - 1).succ := by omega
  have hdiv : (r - 1).factorial ∣ (k + 1).ascFactorial (r - 1) :=
    Nat.factorial_dvd_ascFactorial _ _
  rw [show k.ascFactorial r = k.ascFactorial (r - 1).succ by
      exact congrArg (k.ascFactorial) hpred]
  rw [Nat.ascFactorial_succ, ← Nat.succ_ascFactorial k (r - 1)]
  rw [mul_comm (r - 1).factorial k]
  exact mul_dvd_mul_left k hdiv

private lemma self_dvd_mul_choose (r m : ℕ) (hr : 0 < r) (hrm : r ≤ m) :
    m ∣ r * m.choose r := by
  have hmpos : 0 < m := hr.trans_le hrm
  refine ⟨(m - 1).choose (r - 1), ?_⟩
  have hm : m - 1 + 1 = m := Nat.sub_one_add_one_eq_of_pos hmpos
  have hr' : r - 1 + 1 = r := Nat.sub_one_add_one_eq_of_pos hr
  calc
    r * m.choose r = m.choose r * r := by rw [mul_comm]
    _ = ((m - 1) + 1).choose ((r - 1) + 1) * ((r - 1) + 1) := by
      rw [hm, hr']
    _ = ((m - 1) + 1) * (m - 1).choose (r - 1) := by
      rw [← Nat.add_one_mul_choose_eq]
    _ = m * (m - 1).choose (r - 1) := by rw [hm]

private lemma endpoint_factorization_le_ascFactorial (p r N m : ℕ)
    (hr : 0 < r) (hN : 0 < N) (hm : m ∈ Finset.Icc r (N + r - 1)) :
    (r - 1).factorial.factorization p + m.factorization p ≤
      (Finset.Icc 1 N).sup fun k => (k.ascFactorial r).factorization p := by
  classical
  let k := m - r + 1
  have hrm : r ≤ m := (Finset.mem_Icc.mp hm).1
  have hmM : m ≤ N + r - 1 := (Finset.mem_Icc.mp hm).2
  have hkmem : k ∈ Finset.Icc 1 N := by
    rw [Finset.mem_Icc]
    dsimp [k]
    constructor <;> omega
  have hfact_ne : (r - 1).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hm_ne : m ≠ 0 := Nat.ne_of_gt (hr.trans_le hrm)
  have hprod_ne : (r - 1).factorial * m ≠ 0 := mul_ne_zero hfact_ne hm_ne
  have hblock_ne : k.ascFactorial r ≠ 0 := by
    dsimp [k]
    exact Nat.ne_of_gt (Nat.ascFactorial_pos (m - r) r)
  have hdiv := factorial_mul_endpoint_dvd_ascFactorial r m hr hrm
  have hle :
      ((r - 1).factorial * m).factorization p ≤
        (k.ascFactorial r).factorization p :=
    Nat.factorization_le_factorization_of_dvd_right hdiv hprod_ne hblock_ne
  rw [Nat.factorization_mul hfact_ne hm_ne] at hle
  exact hle.trans (Finset.le_sup (s := Finset.Icc 1 N)
    (f := fun k => (k.ascFactorial r).factorization p) hkmem)

theorem factorization_shiftedRisingLCM (p a r N : ℕ)
    (ha : 0 < a) (hr : 0 < r) (hN : 0 < N) (hNr : r - 1 ≤ N) :
    (shiftedRisingLCM a r N).factorization p =
      (r - 1).factorial.factorization p +
        (intervalLCM a (a + N + r - 2)).factorization p := by
  classical
  by_cases hp : p.Prime
  ·
    let M := a + N + r - 2
    have hblocks_ne : ∀ k ∈ Finset.Icc a (a + N - 1), k.ascFactorial r ≠ 0 := by
      intro k hk
      have hkpos : 0 < k := ha.trans_le (Finset.mem_Icc.mp hk).1
      rw [← Nat.succ_pred_eq_of_pos hkpos]
      exact Nat.ne_of_gt (Nat.ascFactorial_pos (k - 1) r)
    rw [shiftedRisingLCM_eq_Icc hN, Finset.factorization_lcm (p := p) hblocks_ne]
    rw [intervalLCM, factorization_tailLCM p a (a + N + r - 2) ha]
    apply le_antisymm
    · refine Finset.sup_le fun k hk => ?_
      have hkpos : 0 < k := ha.trans_le (Finset.mem_Icc.mp hk).1
      have hlocal :=
        ascFactorial_factorization_le_local_interval p r k hp hr hkpos
      rw [intervalLCM, factorization_tailLCM p k (k + r - 1) hkpos] at hlocal
      exact hlocal.trans (Nat.add_le_add le_rfl
        (Finset.sup_le fun x hx =>
          Finset.le_sup (s := Finset.Icc a (a + N + r - 2))
            (f := fun y => y.factorization p)
            (by
              rw [Finset.mem_Icc] at hk hx ⊢
              constructor
              · exact hk.1.trans hx.1
              · omega)))
    · let S := Finset.Icc a M
      have hSne : S.Nonempty := by
        refine ⟨a, ?_⟩
        rw [Finset.mem_Icc]
        constructor <;> (try simp only [M]) <;> omega
      obtain ⟨m, hm, hsupm⟩ :=
        Finset.exists_mem_eq_sup' (s := S) (H := hSne)
          (f := fun x => x.factorization p)
      have hsup :
          S.sup (fun x => x.factorization p) = m.factorization p := by
        rw [← Finset.sup'_eq_sup hSne]
        exact hsupm
      change (r - 1).factorial.factorization p +
          S.sup (fun x => x.factorization p) ≤
        (Finset.Icc a (a + N - 1)).sup fun k => (k.ascFactorial r).factorization p
      rw [hsup]
      have hfact_ne : (r - 1).factorial ≠ 0 := Nat.factorial_ne_zero _
      have hm_ne : m ≠ 0 := Nat.ne_of_gt (ha.trans_le (Finset.mem_Icc.mp hm).1)
      have hprod_ne : (r - 1).factorial * m ≠ 0 := mul_ne_zero hfact_ne hm_ne
      by_cases hmstart : m ≤ a + N - 1
      · have hkmem : m ∈ Finset.Icc a (a + N - 1) := by
          rw [Finset.mem_Icc]
          exact ⟨(Finset.mem_Icc.mp hm).1, hmstart⟩
        have hblock_ne : m.ascFactorial r ≠ 0 := by
          rw [← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hm_ne)]
          exact Nat.ne_of_gt (Nat.ascFactorial_pos (m - 1) r)
        have hdiv := factorial_mul_startpoint_dvd_ascFactorial r m hr
        have hle :
            ((r - 1).factorial * m).factorization p ≤
              (m.ascFactorial r).factorization p :=
          Nat.factorization_le_factorization_of_dvd_right hdiv hprod_ne hblock_ne
        rw [Nat.factorization_mul hfact_ne hm_ne] at hle
        exact hle.trans (Finset.le_sup (s := Finset.Icc a (a + N - 1))
          (f := fun k => (k.ascFactorial r).factorization p) hkmem)
      · let k := m - r + 1
        have hm_ge_start : a + N ≤ m := by omega
        have hm_ge_endpoint : a + r - 1 ≤ m := by omega
        have hrm : r ≤ m := by omega
        have hk_end : k + (r - 1) = m := by dsimp [k]; omega
        have hkmem : k ∈ Finset.Icc a (a + N - 1) := by
          rw [Finset.mem_Icc]
          constructor
          · omega
          · have hm_upper : m ≤ a + N + r - 2 := by
              simpa [S, M] using (Finset.mem_Icc.mp hm).2
            omega
        have hkpos : 0 < k := ha.trans_le (Finset.mem_Icc.mp hkmem).1
        have hblock_ne : k.ascFactorial r ≠ 0 := by
          rw [← Nat.succ_pred_eq_of_pos hkpos]
          exact Nat.ne_of_gt (Nat.ascFactorial_pos (k - 1) r)
        have hdiv := factorial_mul_endpoint_dvd_ascFactorial r m hr hrm
        have hle :
            ((r - 1).factorial * m).factorization p ≤
              (k.ascFactorial r).factorization p :=
          Nat.factorization_le_factorization_of_dvd_right hdiv hprod_ne hblock_ne
        rw [Nat.factorization_mul hfact_ne hm_ne] at hle
        exact hle.trans (Finset.le_sup (s := Finset.Icc a (a + N - 1))
          (f := fun k => (k.ascFactorial r).factorization p) hkmem)
  · simp [Nat.factorization_eq_zero_of_not_prime, hp]

theorem factorization_risingLCM (p r N : ℕ)
    (hr : 0 < r) (hN : 0 < N) :
    (risingLCM r N).factorization p =
      (r - 1).factorial.factorization p + (tailLCM r N).factorization p := by
  classical
  by_cases hp : p.Prime
  ·
    let M := N + r - 1
    have hblocks_ne : ∀ k ∈ Finset.Icc 1 N, k.ascFactorial r ≠ 0 := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkpos : 0 < k := lt_of_lt_of_le zero_lt_one hk1
      rw [← Nat.succ_pred_eq_of_pos hkpos]
      exact Nat.ne_of_gt (Nat.ascFactorial_pos (k - 1) r)
    rw [risingLCM, Finset.factorization_lcm (p := p) hblocks_ne]
    rw [tailLCM_eq_intervalLCM hN, intervalLCM, factorization_tailLCM p r (N + r - 1) hr]
    apply le_antisymm
    · exact Finset.sup_le fun k hk =>
        ascFactorial_factorization_le p r N k hp hr hk
    · let S := Finset.Icc r (N + r - 1)
      have hSne : S.Nonempty := by
        refine ⟨r, ?_⟩
        rw [Finset.mem_Icc]
        constructor <;> omega
      obtain ⟨m, hm, hsupm⟩ :=
        Finset.exists_mem_eq_sup' (s := S) (H := hSne)
          (f := fun x => x.factorization p)
      have hsup :
          S.sup (fun x => x.factorization p) = m.factorization p := by
        rw [← Finset.sup'_eq_sup hSne]
        exact hsupm
      rw [hsup]
      exact endpoint_factorization_le_ascFactorial p r N m hr hN hm
  · simp [Nat.factorization_eq_zero_of_not_prime, hp]

/-- For `0 < r` and `0 < N`, exact closed form for the lcm of the first `N`
rising factorial blocks of length `r`:
`risingLCM r N = (r - 1).factorial * tailLCM r N`. -/
theorem risingLCM_eq_factorial_mul_tailLCM (r N : ℕ)
    (hr : 0 < r) (hN : 0 < N) :
    risingLCM r N = (r - 1).factorial * tailLCM r N := by
  classical
  have hblocks_ne : risingLCM r N ≠ 0 := by
    dsimp [risingLCM]
    refine finset_lcm_ne_zero ?_
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkpos : 0 < k := lt_of_lt_of_le zero_lt_one hk1
    rw [← Nat.succ_pred_eq_of_pos hkpos]
    exact Nat.ne_of_gt (Nat.ascFactorial_pos (k - 1) r)
  have hfact_ne : (r - 1).factorial ≠ 0 := Nat.factorial_ne_zero _
  have htail_ne : tailLCM r N ≠ 0 := by
    rw [tailLCM_eq_intervalLCM hN]
    dsimp [intervalLCM]
    refine finset_lcm_ne_zero ?_
    intro x hx
    exact Nat.ne_of_gt (hr.trans_le (Finset.mem_Icc.mp hx).1)
  refine Nat.eq_of_factorization_eq hblocks_ne (mul_ne_zero hfact_ne htail_ne) fun p => ?_
  rw [factorization_risingLCM p r N hr hN, Nat.factorization_mul hfact_ne htail_ne]
  rfl

/-- Exact closed form for shifted lcms once every point of the covered interval is
either a block start or a block endpoint: `shiftedRisingLCM a r N =
(r - 1).factorial * intervalLCM a (a + N + r - 2)` for `a, r, N > 0` with
`r - 1 ≤ N`. -/
theorem shiftedRisingLCM_eq_factorial_mul_intervalLCM (a r N : ℕ)
    (ha : 0 < a) (hr : 0 < r) (hN : 0 < N) (hNr : r - 1 ≤ N) :
    shiftedRisingLCM a r N =
      (r - 1).factorial * intervalLCM a (a + N + r - 2) := by
  classical
  have hblocks_ne : shiftedRisingLCM a r N ≠ 0 := by
    rw [shiftedRisingLCM_eq_Icc hN]
    refine finset_lcm_ne_zero ?_
    intro k hk
    have hkpos : 0 < k := ha.trans_le (Finset.mem_Icc.mp hk).1
    rw [← Nat.succ_pred_eq_of_pos hkpos]
    exact Nat.ne_of_gt (Nat.ascFactorial_pos (k - 1) r)
  have hfact_ne : (r - 1).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hinterval_ne : intervalLCM a (a + N + r - 2) ≠ 0 := by
    dsimp [intervalLCM]
    refine finset_lcm_ne_zero ?_
    intro x hx
    exact Nat.ne_of_gt (ha.trans_le (Finset.mem_Icc.mp hx).1)
  refine Nat.eq_of_factorization_eq hblocks_ne (mul_ne_zero hfact_ne hinterval_ne) fun p => ?_
  rw [factorization_shiftedRisingLCM p a r N ha hr hN hNr,
    Nat.factorization_mul hfact_ne hinterval_ne]
  rfl

/-- Fixed-column form of the lcm identity:
`r * lcm_{r ≤ m ≤ M} (m choose r) = lcm(r,r+1,...,M)`. -/
theorem r_mul_columnChooseLCM_eq_intervalLCM (r M : ℕ)
    (hr : 0 < r) (hrM : r ≤ M) :
    r * columnChooseLCM r M = intervalLCM r M := by
  classical
  let S := Finset.Icc r M
  have hSne : S.Nonempty := by
    refine ⟨r, ?_⟩
    simp [S, hrM]
  have hchoose_ne : ∀ m ∈ S, m.choose r ≠ 0 := by
    intro m hm
    exact Nat.choose_ne_zero (Finset.mem_Icc.mp hm).1
  have hcol_ne : columnChooseLCM r M ≠ 0 := by
    dsimp [columnChooseLCM, S] at hchoose_ne ⊢
    exact finset_lcm_ne_zero hchoose_ne
  have hinterval_ne : intervalLCM r M ≠ 0 := by
    dsimp [intervalLCM]
    refine finset_lcm_ne_zero ?_
    intro x hx
    exact Nat.ne_of_gt (hr.trans_le (Finset.mem_Icc.mp hx).1)
  refine Nat.eq_of_factorization_eq (mul_ne_zero hr.ne' hcol_ne) hinterval_ne fun p => ?_
  rw [Nat.factorization_mul hr.ne' hcol_ne]
  change r.factorization p + (S.lcm fun m => m.choose r).factorization p =
    (S.lcm id).factorization p
  rw [Finset.factorization_lcm (s := S) (f := (fun m => m.choose r)) (p := p) hchoose_ne]
  rw [Finset.factorization_lcm (s := S) (f := id) (p := p) (by
    intro x hx
    exact Nat.ne_of_gt (hr.trans_le (Finset.mem_Icc.mp hx).1))]
  by_cases hp : p.Prime
  · apply le_antisymm
    · obtain ⟨m, hm, hsupm⟩ :=
        Finset.exists_mem_eq_sup' (s := S) (H := hSne)
          (f := fun x => (x.choose r).factorization p)
      have hsup :
          S.sup (fun x => (x.choose r).factorization p) =
            (m.choose r).factorization p := by
        rw [← Finset.sup'_eq_sup hSne]
        exact hsupm
      rw [hsup]
      have hrm : r ≤ m := (Finset.mem_Icc.mp hm).1
      have hchoose_m_ne : m.choose r ≠ 0 := Nat.choose_ne_zero hrm
      have hmul_factor :
          (r * m.choose r).factorization p =
            r.factorization p + (m.choose r).factorization p := by
        rw [Nat.factorization_mul hr.ne' hchoose_m_ne]
        rfl
      rw [← hmul_factor]
      exact (r_mul_choose_factorization_le_interval_sup hp hr hrm).trans
        (Finset.sup_le fun x hx =>
          Finset.le_sup (s := S) (f := fun y => y.factorization p)
            (by
              rw [Finset.mem_Icc] at hx hm ⊢
              exact ⟨hx.1, hx.2.trans hm.2⟩))
    · obtain ⟨m, hm, hsupm⟩ :=
        Finset.exists_mem_eq_sup' (s := S) (H := hSne)
          (f := fun x => x.factorization p)
      have hsup :
          S.sup (fun x => (id x).factorization p) = m.factorization p := by
        change S.sup (fun x => x.factorization p) = m.factorization p
        rw [← Finset.sup'_eq_sup hSne]
        exact hsupm
      rw [hsup]
      have hrm : r ≤ m := (Finset.mem_Icc.mp hm).1
      have hm_ne : m ≠ 0 := Nat.ne_of_gt (hr.trans_le hrm)
      have hchoose_m_ne : m.choose r ≠ 0 := Nat.choose_ne_zero hrm
      have hmul_ne : r * m.choose r ≠ 0 := mul_ne_zero hr.ne' hchoose_m_ne
      have hdiv := self_dvd_mul_choose r m hr hrm
      have hle :
          m.factorization p ≤ (r * m.choose r).factorization p :=
        Nat.factorization_le_factorization_of_dvd_right hdiv hm_ne hmul_ne
      rw [Nat.factorization_mul hr.ne' hchoose_m_ne] at hle
      exact hle.trans (Nat.add_le_add_left
        (Finset.le_sup (s := S)
          (f := fun x => (x.choose r).factorization p) hm)
        (r.factorization p))
  · simp [Nat.factorization_eq_zero_of_not_prime, hp]

/-- For `0 < r ≤ M`, the fixed-column lcm equals the interval lcm divided by `r`:
`columnChooseLCM r M = intervalLCM r M / r`. -/
theorem columnChooseLCM_eq_intervalLCM_div (r M : ℕ)
    (hr : 0 < r) (hrM : r ≤ M) :
    columnChooseLCM r M = intervalLCM r M / r :=
  Nat.eq_div_of_mul_eq_right hr.ne'
    (r_mul_columnChooseLCM_eq_intervalLCM r M hr hrM)

/-- If the largest `p`-power not exceeding the right endpoint lies in the interval,
then the interval lcm has exactly that `p`-adic exponent. -/
theorem intervalLCM_factorization_eq_log_of_visible (p r M : ℕ)
    (hp : p.Prime) (hr : 0 < r) (hrM : r ≤ M)
    (hvisible : r ≤ p ^ Nat.log p M) :
    (intervalLCM r M).factorization p = Nat.log p M := by
  classical
  rw [intervalLCM, factorization_tailLCM p r M hr]
  apply le_antisymm
  · refine Finset.sup_le fun x hx => ?_
    have hxpos : x ≠ 0 := Nat.ne_of_gt (hr.trans_le (Finset.mem_Icc.mp hx).1)
    have hpow_le_x : p ^ x.factorization p ≤ x := Nat.ordProj_le p hxpos
    exact (Nat.le_log_of_pow_le hp.one_lt hpow_le_x).trans
      (Nat.log_mono_right (Finset.mem_Icc.mp hx).2)
  · have hMpos : M ≠ 0 := Nat.ne_of_gt (hr.trans_le hrM)
    have hxmem : p ^ Nat.log p M ∈ Finset.Icc r M := by
      rw [Finset.mem_Icc]
      exact ⟨hvisible, Nat.pow_log_le_self p hMpos⟩
    have hpowfac : (p ^ Nat.log p M).factorization p = Nat.log p M :=
      Nat.factorization_pow_self hp
    rw [← hpowfac]
    exact Finset.le_sup (s := Finset.Icc r M) (f := fun x => x.factorization p) hxmem

/-- Prime-by-prime form of the main theorem when the largest visible `p`-power
lies in the interval `[r,N+r-1]`. -/
theorem risingLCM_factorization_eq_factorial_add_log_of_visible (p r N : ℕ)
    (hp : p.Prime) (hr : 0 < r) (hN : 0 < N)
    (hvisible : r ≤ p ^ Nat.log p (N + r - 1)) :
    (risingLCM r N).factorization p =
      (r - 1).factorial.factorization p + Nat.log p (N + r - 1) := by
  have hrM : r ≤ N + r - 1 := by omega
  rw [factorization_risingLCM p r N hr hN]
  have htail :
      (tailLCM r N).factorization p = Nat.log p (N + r - 1) := by
    simpa [tailLCM_eq_intervalLCM hN, intervalLCM] using
      intervalLCM_factorization_eq_log_of_visible p r (N + r - 1) hp hr hrM hvisible
  rw [htail]

end Nat.RisingFactorialLCM
