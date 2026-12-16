/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ComputeDegree
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# At most `2n - 1` steady states in the `n`-site futile cycle

The `n`-site sequential distributive phosphorylation–dephosphorylation cycle (`n ≥ 1`) has the
`3n + 3` species `S_0, …, S_n`, `ES_0, …, ES_{n-1}`, `FS_1, …, FS_n`, `E` and `F`, and the `6n`
reactions, for `j = 0, …, n - 1`,
`S_j + E → ES_j` (`kon_j`), `ES_j → S_j + E` (`koff_j`), `ES_j → S_{j+1} + E` (`kcat_j`),
`S_{j+1} + F → FS_{j+1}` (`lon_j`), `FS_{j+1} → S_{j+1} + F` (`loff_j`),
`FS_{j+1} → S_j + F` (`lcat_j`),
with full mass-action kinetics and all `6n` rate constants positive. Writing `s_i`, `c_j`,
`d_{j+1}`, `e`, `f` for the concentrations, the conserved totals are
`E_tot = e + ∑_j c_j`, `F_tot = f + ∑_j d_{j+1}` and `S_tot = ∑_i s_i + ∑_j c_j + ∑_j d_{j+1}`.

**Theorem 3** (Wang–Sontag 2008). For every choice of positive rate constants `κ` and positive
totals `C = (E_tot, F_tot, S_tot)`, the system has at most `2n - 1` positive steady states: the
set of states with every concentration positive, the mass-action field zero, and the totals
equal to `C` has at most `2n - 1` points.

The bound counts distinct states (`Set.encard`), so it also asserts finiteness. The journal
version is followed; its arXiv preprint has index typos in the reaction list. The concentration
of `FS_{j+1}` is stored at index `j`.

After normalizing by a positive reference state, the proof uses the free enzyme ratio to
distinguish states with fixed totals. Elimination gives a polynomial of degree `2n + 1` with
a negative root. Writing `r` for the normalized ratio of enzyme totals and `L` for the
elimination denominator, either `L(r) = 0` gives a double root, or `L(r) ≠ 0` gives an
inadmissible positive root. Counting distinct roots proves the bound.

Sources: L. Wang, E. D. Sontag, "On the number of steady states in a multiple futile cycle",
J. Math. Biol. 57 (2008) 29–52, Section 3, Eqs. (1)–(2), and Section 4.2, Theorem 3
(arXiv:0704.0036).
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.FutileCycleSteadyStatesWanted

/-- A state of the `n`-site futile cycle: substrate forms `s i = [S_i]` (`i ≤ n`), complexes
`c j = [ES_j]` and `d j = [FS_{j+1}]` (`j < n`), and free enzymes `e = [E]`, `f = [F]`. -/
structure State (n : ℕ) where
  /-- The substrate forms `S_0, …, S_n`. -/
  s : Fin (n + 1) → ℝ
  /-- The kinase–substrate complexes `ES_0, …, ES_{n-1}`. -/
  c : Fin n → ℝ
  /-- The phosphatase–substrate complexes `FS_1, …, FS_n` (index `j` holds `FS_{j+1}`). -/
  d : Fin n → ℝ
  /-- The free kinase `E`. -/
  e : ℝ
  /-- The free phosphatase `F`. -/
  f : ℝ

/-- The `6n` rate constants, indexed by `j < n`: `kon_j`, `koff_j` and `kcat_j` for
`S_j + E → ES_j`, `ES_j → S_j + E` and `ES_j → S_{j+1} + E`, and `lon_j`, `loff_j` and `lcat_j`
for `S_{j+1} + F → FS_{j+1}`, `FS_{j+1} → S_{j+1} + F` and `FS_{j+1} → S_j + F`. -/
structure Rates (n : ℕ) where
  /-- Binding `S_j + E → ES_j`. -/
  kon : Fin n → ℝ
  /-- Unbinding `ES_j → S_j + E`. -/
  koff : Fin n → ℝ
  /-- Catalysis `ES_j → S_{j+1} + E`. -/
  kcat : Fin n → ℝ
  /-- Binding `S_{j+1} + F → FS_{j+1}`. -/
  lon : Fin n → ℝ
  /-- Unbinding `FS_{j+1} → S_{j+1} + F`. -/
  loff : Fin n → ℝ
  /-- Catalysis `FS_{j+1} → S_j + F`. -/
  lcat : Fin n → ℝ

namespace State

variable {n : ℕ} (κ : Rates n) (x : State n)

/-- The mass-action rate of change of `S_i`: reactions `j = i` consume or return `S_i` through
`E` (`- kon_i s_i e + koff_i c_i`) and produce it from `FS_{i+1}` (`+ lcat_i d_i`); reactions
`j = i - 1` produce it from `ES_{i-1}` (`+ kcat_{i-1} c_{i-1}`) and consume or return it through
`F` (`- lon_{i-1} s_i f + loff_{i-1} d_{i-1}`). -/
noncomputable def ds (i : Fin (n + 1)) : ℝ :=
  (∑ j : Fin n, if j.castSucc = i then
      -(κ.kon j * x.s i * x.e) + κ.koff j * x.c j + κ.lcat j * x.d j else 0) +
    ∑ j : Fin n, if j.succ = i then
      κ.kcat j * x.c j - κ.lon j * x.s i * x.f + κ.loff j * x.d j else 0

/-- The mass-action rate of change of `ES_j`: `kon_j s_j e - (koff_j + kcat_j) c_j`. -/
noncomputable def dc (j : Fin n) : ℝ :=
  κ.kon j * x.s j.castSucc * x.e - (κ.koff j + κ.kcat j) * x.c j

/-- The mass-action rate of change of `FS_{j+1}`: `lon_j s_{j+1} f - (loff_j + lcat_j) d_j`, where
`d_j = [FS_{j+1}]`. -/
noncomputable def dd (j : Fin n) : ℝ :=
  κ.lon j * x.s j.succ * x.f - (κ.loff j + κ.lcat j) * x.d j

/-- The mass-action rate of change of `E`: `∑_j (-kon_j s_j e + (koff_j + kcat_j) c_j)`. -/
noncomputable def de : ℝ :=
  ∑ j, (-(κ.kon j * x.s j.castSucc * x.e) + (κ.koff j + κ.kcat j) * x.c j)

/-- The mass-action rate of change of `F`: `∑_j (-lon_j s_{j+1} f + (loff_j + lcat_j) d_j)`, where
`d_j = [FS_{j+1}]`. -/
noncomputable def df : ℝ :=
  ∑ j, (-(κ.lon j * x.s j.succ * x.f) + (κ.loff j + κ.lcat j) * x.d j)

/-- All concentrations are positive. -/
def IsPositive : Prop :=
  (∀ i, 0 < x.s i) ∧ (∀ j, 0 < x.c j) ∧ (∀ j, 0 < x.d j) ∧ 0 < x.e ∧ 0 < x.f

/-- The mass-action vector field vanishes. -/
def IsSteady : Prop :=
  (∀ i, x.ds κ i = 0) ∧ (∀ j, x.dc κ j = 0) ∧ (∀ j, x.dd κ j = 0) ∧ x.de κ = 0 ∧ x.df κ = 0

/-- The conserved totals equal `(Etot, Ftot, Stot)`: `e + ∑_j c_j = Etot`, `f + ∑_j d_j = Ftot` and
`∑_i s_i + ∑_j c_j + ∑_j d_j = Stot`, where `d_j = [FS_{j+1}]`. -/
def HasTotals (Etot Ftot Stot : ℝ) : Prop :=
  x.e + ∑ j, x.c j = Etot ∧ x.f + ∑ j, x.d j = Ftot ∧
    ∑ i, x.s i + ∑ j, x.c j + ∑ j, x.d j = Stot

end State

/-- The positive steady states with totals `(Etot, Ftot, Stot)`. -/
def positiveSteadyStates {n : ℕ} (κ : Rates n) (Etot Ftot Stot : ℝ) : Set (State n) :=
  {x | x.IsPositive ∧ x.IsSteady κ ∧ x.HasTotals Etot Ftot Stot}

private theorem catalytic_balance {n : ℕ} {κ : Rates n} {x : State n}
    (hx : x.IsSteady κ) (j : Fin n) : κ.kcat j * x.c j = κ.lcat j * x.d j := by
  classical
  let g : Fin n → ℝ := fun k => κ.kcat k * x.c k - κ.lcat k * x.d k
  have hdiv (i : Fin (n + 1)) :
      (∑ k : Fin n, if k.castSucc = i then -g k else 0) +
        (∑ k : Fin n, if k.succ = i then g k else 0) = 0 := by
    conv_rhs => rw [← hx.1 i]
    unfold State.ds
    congr 1 <;> apply Finset.sum_congr rfl <;> intro k _
    · split_ifs with hk
      · rw [← hk]
        have h := hx.2.1 k
        dsimp [State.dc] at h
        dsimp [g]
        linarith
      · rfl
    · split_ifs with hk
      · rw [← hk]
        have h := hx.2.2.1 k
        dsimp [State.dd] at h
        dsimp [g]
        linarith
      · rfl
  have hz (m : ℕ) : ∀ k : Fin n, k.val = m → g k = 0 := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k hk
      have h := hdiv k.castSucc
      have hleft : (∑ l : Fin n, if l.castSucc = k.castSucc then -g l else 0) =
          -g k := by simp
      have hright : (∑ l : Fin n, if l.succ = k.castSucc then g l else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro l _
        split_ifs with hl
        · have hv := congrArg Fin.val hl
          simp only [Fin.val_succ, Fin.val_castSucc] at hv
          exact ih l.val (by omega) l rfl
        · rfl
      rw [hleft, hright] at h
      linarith
  have h := hz j.val j rfl
  dsimp [g] at h
  linarith

private theorem substrate_recurrence {n : ℕ} {κ : Rates n} {x : State n}
    (hkoff : ∀ j, 0 < κ.koff j) (hkcat : ∀ j, 0 < κ.kcat j)
    (hlon : ∀ j, 0 < κ.lon j) (hlcat : ∀ j, 0 < κ.lcat j)
    (hx : x.IsSteady κ) (hf : 0 < x.f) (j : Fin n) :
    x.s j.succ =
      (κ.kon j * κ.kcat j * (κ.loff j + κ.lcat j) /
        ((κ.koff j + κ.kcat j) * κ.lon j * κ.lcat j)) *
        x.s j.castSucc * (x.e / x.f) := by
  have hc := hx.2.1 j
  have hd := hx.2.2.1 j
  have hb := catalytic_balance hx j
  dsimp [State.dc] at hc
  dsimp [State.dd] at hd
  have hK := ne_of_gt (add_pos (hkoff j) (hkcat j))
  have hL := ne_of_gt (hlon j)
  have hC := ne_of_gt (hlcat j)
  field_simp [hK, hL, hC, ne_of_gt hf]
  linear_combination
    κ.lcat j * (κ.koff j + κ.kcat j) * hd -
      κ.kcat j * (κ.loff j + κ.lcat j) * hc -
      (κ.koff j + κ.kcat j) * (κ.loff j + κ.lcat j) * hb

private theorem substrate_scaling {n : ℕ} {κ : Rates n} {x y : State n}
    (hkoff : ∀ j, 0 < κ.koff j) (hkcat : ∀ j, 0 < κ.kcat j)
    (hlon : ∀ j, 0 < κ.lon j) (hlcat : ∀ j, 0 < κ.lcat j)
    (hx : x.IsSteady κ) (hy : y.IsSteady κ) (hxf : 0 < x.f) (hyf : 0 < y.f)
    {t u : ℝ} (hbase : y.s 0 = t * x.s 0)
    (hratio : y.e / y.f = x.e / x.f * u) (i : Fin (n + 1)) :
    y.s i = t * x.s i * u ^ i.val := by
  induction i using Fin.induction with
  | zero => simpa using hbase
  | succ i hi =>
    rw [substrate_recurrence hkoff hkcat hlon hlcat hy hyf,
      substrate_recurrence hkoff hkcat hlon hlcat hx hxf, hratio, hi]
    simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
    ring

private theorem complex_scaling {n : ℕ} {κ : Rates n} {x y : State n}
    (hkoff : ∀ j, 0 < κ.koff j) (hkcat : ∀ j, 0 < κ.kcat j)
    (hx : x.IsSteady κ) (hy : y.IsSteady κ) (he : 0 < x.e)
    {t u : ℝ} (hs : ∀ i, y.s i = t * x.s i * u ^ i.val) (j : Fin n) :
    y.c j = t * (y.e / x.e) * x.c j * u ^ j.val := by
  have hc := hx.2.1 j
  have hd := hy.2.1 j
  dsimp [State.dc] at hc hd
  rw [hs j.castSucc] at hd
  simp only [Fin.val_castSucc] at hd
  apply (mul_right_inj' (ne_of_gt (add_pos (hkoff j) (hkcat j)))).mp
  field_simp [ne_of_gt he]
  linear_combination t * y.e * u ^ j.val * hc - x.e * hd

private theorem phosphatase_scaling {n : ℕ} {κ : Rates n} {x y : State n}
    (hloff : ∀ j, 0 < κ.loff j) (hlcat : ∀ j, 0 < κ.lcat j)
    (hx : x.IsSteady κ) (hy : y.IsSteady κ) (hf : 0 < x.f)
    {t u : ℝ} (hs : ∀ i, y.s i = t * x.s i * u ^ i.val) (j : Fin n) :
    y.d j = t * (y.f / x.f) * x.d j * u ^ (j.val + 1) := by
  have hc := hx.2.2.1 j
  have hd := hy.2.2.1 j
  dsimp [State.dd] at hc hd
  rw [hs j.succ] at hd
  simp only [Fin.val_succ] at hd
  apply (mul_right_inj' (ne_of_gt (add_pos (hloff j) (hlcat j)))).mp
  field_simp [ne_of_gt hf]
  linear_combination t * y.f * u ^ (j.val + 1) * hc - x.f * hd

private theorem same_ratio_same_state {n : ℕ} {κ : Rates n} {x y : State n}
    (hkoff : ∀ j, 0 < κ.koff j) (hkcat : ∀ j, 0 < κ.kcat j)
    (hlon : ∀ j, 0 < κ.lon j) (hloff : ∀ j, 0 < κ.loff j)
    (hlcat : ∀ j, 0 < κ.lcat j) {Etot Ftot Stot : ℝ}
    (hx : x ∈ positiveSteadyStates κ Etot Ftot Stot)
    (hy : y ∈ positiveSteadyStates κ Etot Ftot Stot)
    (hratio : y.e / y.f = x.e / x.f) : y = x := by
  let t := y.s 0 / x.s 0
  have ht : 0 < t := div_pos (hy.1.1 0) (hx.1.1 0)
  have hs : ∀ i, y.s i = t * x.s i := fun i => by
    simpa using substrate_scaling hkoff hkcat hlon hlcat hx.2.1 hy.2.1
      hx.1.2.2.2.2 hy.1.2.2.2.2 (t := t) (u := 1)
      (by dsimp [t]; field_simp [ne_of_gt (hx.1.1 0)]) (by simpa using hratio) i
  have hc : ∀ j, y.c j = t * (y.e / x.e) * x.c j := fun j => by
    simpa using complex_scaling hkoff hkcat hx.2.1 hy.2.1 hx.1.2.2.2.1
      (u := 1) (by simpa using hs) j
  have hd : ∀ j, y.d j = t * (y.f / x.f) * x.d j := fun j => by
    simpa using phosphatase_scaling hloff hlcat hx.2.1 hy.2.1 hx.1.2.2.2.2
      (u := 1) (by simpa using hs) j
  let A := ∑ j, x.c j
  let B := ∑ j, x.d j
  let C := ∑ i, x.s i
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => (hx.1.2.1 j).le
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => (hx.1.2.2.1 j).le
  have hC : 0 < C := Finset.sum_pos (fun i _ => hx.1.1 i) (by simp)
  have hsc : ∑ j, y.c j = t * (y.e / x.e) * A := by
    simp only [hc, A, Finset.mul_sum]
  have hsd : ∑ j, y.d j = t * (y.f / x.f) * B := by
    simp only [hd, B, Finset.mul_sum]
  have hss : ∑ i, y.s i = t * C := by simp only [hs, C, Finset.mul_sum]
  have hE : y.e + t * (y.e / x.e) * A = x.e + A := by
    rw [← hsc]
    exact hy.2.2.1.trans hx.2.2.1.symm
  have hF : y.f + t * (y.f / x.f) * B = x.f + B := by
    rw [← hsd]
    exact hy.2.2.2.1.trans hx.2.2.2.1.symm
  have hS : t * C - y.e - y.f = C - x.e - x.f := by
    have h := hy.2.2.2.2.trans hx.2.2.2.2.symm
    rw [hss, hsc, hsd] at h
    change t * C + t * (y.e / x.e) * A + t * (y.f / x.f) * B = C + A + B at h
    linarith
  have heq : y.e * (x.e + A) + (t - 1) * y.e * A = x.e * (x.e + A) := by
    field_simp [ne_of_gt hx.1.2.2.2.1] at hE
    nlinarith only [hE]
  have hfq : y.f * (x.f + B) + (t - 1) * y.f * B = x.f * (x.f + B) := by
    field_simp [ne_of_gt hx.1.2.2.2.2] at hF
    nlinarith only [hF]
  have hEA : 0 < x.e + A := add_pos_of_pos_of_nonneg hx.1.2.2.2.1 hA
  have hFB : 0 < x.f + B := add_pos_of_pos_of_nonneg hx.1.2.2.2.2 hB
  have htone : t = 1 := by
    rcases le_total 1 t with h | h
    · have he : y.e ≤ x.e := by
        have hh := mul_nonneg (sub_nonneg.mpr h) (mul_nonneg hy.1.2.2.2.1.le hA)
        nlinarith only [heq, hh, hEA]
      have hf : y.f ≤ x.f := by
        have hh := mul_nonneg (sub_nonneg.mpr h) (mul_nonneg hy.1.2.2.2.2.le hB)
        nlinarith only [hfq, hh, hFB]
      nlinarith only [h, he, hf, hS, hC]
    · have he : x.e ≤ y.e := by
        have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
          (mul_nonneg hy.1.2.2.2.1.le hA)
        nlinarith only [heq, hh, hEA]
      have hf : x.f ≤ y.f := by
        have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
          (mul_nonneg hy.1.2.2.2.2.le hB)
        nlinarith only [hfq, hh, hFB]
      nlinarith only [h, he, hf, hS, hC]
  have he : y.e = x.e := by rw [htone] at heq; nlinarith only [heq, hEA]
  have hf : y.f = x.f := by rw [htone] at hfq; nlinarith only [hfq, hFB]
  have hse : y.s = x.s := funext fun i => by simpa [htone] using hs i
  have hce : y.c = x.c := funext fun j => by
    simpa [htone, he, ne_of_gt hx.1.2.2.2.1] using hc j
  have hde : y.d = x.d := funext fun j => by
    simpa [htone, hf, ne_of_gt hx.1.2.2.2.2] using hd j
  cases x
  cases y
  simp_all

open scoped Classical in
private theorem concentrationPolynomial_eval {m : ℕ} (v : Fin (m + 1) → ℝ) (u : ℝ) :
    (Polynomial.ofFn (m + 1) v).eval u = ∑ i, v i * u ^ i.val := by
  rw [Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum]
  simp

open scoped Classical in
private theorem concentrationPolynomial_degree {m : ℕ} (v : Fin (m + 1) → ℝ)
    (h : v (Fin.last m) ≠ 0) : (Polynomial.ofFn (m + 1) v).natDegree = m := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · have := Polynomial.ofFn_natDegree_lt (by omega : 1 ≤ m + 1) v
    omega
  · rw [Polynomial.ofFn_coeff_eq_val_of_lt v (Nat.lt_succ_self m)]
    exact h

open scoped Classical in
private theorem concentrationPolynomial_positive {m : ℕ} (v : Fin (m + 1) → ℝ)
    (hv : ∀ i, 0 < v i) {u : ℝ} (hu : 0 < u) :
    0 < (Polynomial.ofFn (m + 1) v).eval u := by
  rw [concentrationPolynomial_eval]
  exact Finset.sum_pos (fun i _ => mul_pos (hv i) (pow_pos hu _)) (by simp)

private theorem elimination_identity (t u f A D C r F E V S : ℝ) (hf : f ≠ 0)
    (hEF : E = r * F) (hE : u * f * (1 + t * A) = E)
    (hF : f * (1 + t * u * D) = F)
    (hS : t * C + t * u * f * V = S) :
    C * (r - u) * (A - u * D) + F * u * (r - u) * V * (A - r * D) -
      S * u * (A - r * D) * (A - u * D) = 0 := by
  have hL : t * u * (A - r * D) = r - u := by
    apply (mul_left_inj' hf).mp
    linear_combination hE - r * hF + hEF
  have hH : f * (A - u * D) = F * (A - r * D) := by
    linear_combination (A - r * D) * hF - f * D * hL
  linear_combination
    u * (A - r * D) * (A - u * D) * hS -
      (A - u * D) * (C + u * f * V) * hL - u * (r - u) * V * hH

open scoped Classical in
private noncomputable def steadyPolynomial {m : ℕ} (x : State (m + 1))
    (Etot Ftot Stot : ℝ) : Polynomial ℝ :=
  let A := Polynomial.ofFn (m + 1) (fun j => x.c j / x.e)
  let D := Polynomial.ofFn (m + 1) (fun j => x.d j / x.f)
  let C := Polynomial.ofFn (m + 2) x.s
  let F := Ftot / x.f
  let r := (Etot / x.e) / F
  let L := A - Polynomial.C r * D
  let H := A - Polynomial.X * D
  C * (Polynomial.C r - Polynomial.X) * H +
    Polynomial.C F * Polynomial.X * (Polynomial.C r - Polynomial.X) *
      (Polynomial.C x.e * A + Polynomial.C x.f * D) * L -
    Polynomial.C Stot * Polynomial.X * L * H

open scoped Classical in
private theorem steadyPolynomial_constraints {m : ℕ} {κ : Rates (m + 1)} {x y : State (m + 1)}
    (hkoff : ∀ j, 0 < κ.koff j) (hkcat : ∀ j, 0 < κ.kcat j)
    (hlon : ∀ j, 0 < κ.lon j) (hloff : ∀ j, 0 < κ.loff j)
    (hlcat : ∀ j, 0 < κ.lcat j) {Etot Ftot Stot : ℝ} (hFtot : 0 < Ftot)
    (hx : x ∈ positiveSteadyStates κ Etot Ftot Stot)
    (hy : y ∈ positiveSteadyStates κ Etot Ftot Stot) :
    (steadyPolynomial x Etot Ftot Stot).IsRoot ((y.e / y.f) / (x.e / x.f)) ∧
      let u := (y.e / y.f) / (x.e / x.f)
      let r := (Etot / x.e) / (Ftot / x.f)
      0 ≤ (r - u) * ((Polynomial.ofFn (m + 1) (fun j => x.c j / x.e)).eval u -
        r * (Polynomial.ofFn (m + 1) (fun j => x.d j / x.f)).eval u) := by
  let t := y.s 0 / x.s 0
  let u := (y.e / y.f) / (x.e / x.f)
  let f := y.f / x.f
  let A := Polynomial.ofFn (m + 1) (fun j => x.c j / x.e)
  let D := Polynomial.ofFn (m + 1) (fun j => x.d j / x.f)
  let C := Polynomial.ofFn (m + 2) x.s
  let F := Ftot / x.f
  let E := Etot / x.e
  let r := E / F
  have hxe := ne_of_gt hx.1.2.2.2.1
  have hxf := ne_of_gt hx.1.2.2.2.2
  have hyf := ne_of_gt hy.1.2.2.2.2
  have hF : F ≠ 0 := ne_of_gt (div_pos hFtot hx.1.2.2.2.2)
  have hf : f ≠ 0 := div_ne_zero hyf hxf
  have hnorm : y.e / x.e = u * f := by
    dsimp [u, f]
    field_simp
  have hratio : y.e / y.f = x.e / x.f * u := by
    dsimp [u]
    field_simp
  have hs : ∀ i, y.s i = t * x.s i * u ^ i.val :=
    substrate_scaling hkoff hkcat hlon hlcat hx.2.1 hy.2.1
      hx.1.2.2.2.2 hy.1.2.2.2.2
      (by dsimp [t]; field_simp [ne_of_gt (hx.1.1 0)]) hratio
  have hc := complex_scaling hkoff hkcat hx.2.1 hy.2.1 hx.1.2.2.2.1 hs
  have hd := phosphatase_scaling hloff hlcat hx.2.1 hy.2.1 hx.1.2.2.2.2 hs
  have hsc : ∑ j, y.c j = t * y.e * A.eval u := by
    rw [concentrationPolynomial_eval, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hc j]
    ring
  have hsd : ∑ j, y.d j = t * y.f * u * D.eval u := by
    rw [concentrationPolynomial_eval, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hd j, pow_succ]
    ring
  have hss : ∑ i, y.s i = t * C.eval u := by
    rw [concentrationPolynomial_eval, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hs i]; ring
  have heq : u * f * (1 + t * A.eval u) = E := by
    rw [← hnorm]
    have h := hy.2.2.1
    rw [hsc] at h
    dsimp [E]
    field_simp
    linear_combination h
  have hfq : f * (1 + t * u * D.eval u) = F := by
    have h := hy.2.2.2.1
    rw [hsd] at h
    dsimp [f, F]
    field_simp
    linear_combination h
  have hsq : t * C.eval u + t * u * f * (x.e * A.eval u + x.f * D.eval u) = Stot := by
    have h := hy.2.2.2.2
    rw [hss, hsc, hsd] at h
    have hyfu : y.f * u = x.f * (y.e / x.e) := by
      dsimp [f] at hnorm
      field_simp at hnorm ⊢
      nlinarith only [hnorm]
    rw [mul_assoc t y.f u, hyfu] at h
    rw [mul_assoc t u f, ← hnorm]
    field_simp at h ⊢
    nlinarith only [h]
  have h := elimination_identity t u f (A.eval u) (D.eval u) (C.eval u)
    r F E (x.e * A.eval u + x.f * D.eval u) Stot hf
    (by dsimp [r]; field_simp) heq hfq hsq
  constructor
  · change (steadyPolynomial x Etot Ftot Stot).eval u = 0
    simpa only [steadyPolynomial, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using h
  · change 0 ≤ (r - u) * (A.eval u - r * D.eval u)
    have hL : t * u * (A.eval u - r * D.eval u) = r - u := by
      apply (mul_left_inj' hf).mp
      linear_combination heq - r * hfq + (by dsimp [r]; field_simp : E = r * F)
    have ht : 0 < t := div_pos (hy.1.1 0) (hx.1.1 0)
    have hu : 0 < u := div_pos (div_pos hy.1.2.2.2.1 hy.1.2.2.2.2)
      (div_pos hx.1.2.2.2.1 hx.1.2.2.2.2)
    rw [← hL, mul_assoc]
    exact mul_nonneg (mul_pos ht hu).le (mul_self_nonneg _)

open Polynomial in
private theorem elimination_degree {m : ℕ} (A D C : Polynomial ℝ) (r F e f S : ℝ)
    (hA : A.natDegree ≤ m) (hD : D.natDegree = m) (hC : C.natDegree = m + 1)
    (hDl : 0 < D.leadingCoeff) (hCl : 0 < C.leadingCoeff) :
    let L := A - Polynomial.C r * D
    let H := A - X * D
    let P := C * (Polynomial.C r - X) * H +
      Polynomial.C F * X * (Polynomial.C r - X) *
        (Polynomial.C e * A + Polynomial.C f * D) * L -
      Polynomial.C S * X * L * H
    P.natDegree = 2 * m + 3 ∧ 0 < P.leadingCoeff := by
  let L := A - Polynomial.C r * D
  let H := A - X * D
  let V := Polynomial.C e * A + Polynomial.C f * D
  let p0 := C * (Polynomial.C r - X) * H
  let p1 := Polynomial.C F * X * (Polynomial.C r - X) * V * L
  let p2 := Polynomial.C S * X * L * H
  have hDn : D ≠ 0 := leadingCoeff_ne_zero.mp (ne_of_gt hDl)
  have hCn : C ≠ 0 := leadingCoeff_ne_zero.mp (ne_of_gt hCl)
  have hXD : (X * D).natDegree = m + 1 := by
    rw [natDegree_mul (X_ne_zero) hDn, natDegree_X, hD]
    omega
  have hHD : H.natDegree = m + 1 := by
    dsimp [H]
    rw [natDegree_sub_eq_right_of_natDegree_lt (by omega)]
    exact hXD
  have hHl : H.leadingCoeff = -D.leadingCoeff := by
    dsimp [H]
    rw [leadingCoeff_sub_of_degree_lt' (degree_lt_degree (by omega)), leadingCoeff_mul]
    simp
  have hHn : H ≠ 0 := leadingCoeff_ne_zero.mp (by rw [hHl]; exact neg_ne_zero.mpr hDl.ne')
  have hJ : (Polynomial.C r - X : Polynomial ℝ).natDegree = 1 := by compute_degree; norm_num
  have hJl : (Polynomial.C r - X : Polynomial ℝ).leadingCoeff = -1 := by
    rw [leadingCoeff, hJ]
    simp
  have hJn : (Polynomial.C r - X : Polynomial ℝ) ≠ 0 := by
    exact leadingCoeff_ne_zero.mp (by rw [hJl]; norm_num)
  have hp0d : p0.natDegree = 2 * m + 3 := by
    dsimp [p0]
    rw [natDegree_mul (mul_ne_zero hCn hJn) hHn, natDegree_mul hCn hJn, hC, hJ, hHD]
    omega
  have hp0l : p0.leadingCoeff = C.leadingCoeff * D.leadingCoeff := by
    dsimp [p0]
    rw [leadingCoeff_mul, leadingCoeff_mul, hJl, hHl]
    ring
  have hp1 : p1.natDegree ≤ 2 * m + 2 := by
    dsimp [p1, V, L]
    compute_degree
    omega
  have hp2 : p2.natDegree ≤ 2 * m + 2 := by
    dsimp [p2, L, H]
    compute_degree
    omega
  have hp01 : (p0 + p1).natDegree = 2 * m + 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega), hp0d]
  change (p0 + p1 - p2).natDegree = 2 * m + 3 ∧ 0 < (p0 + p1 - p2).leadingCoeff
  constructor
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by omega), hp01]
  · rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree (by omega)),
      leadingCoeff_add_of_degree_lt' (degree_lt_degree (by omega)), hp0l]
    exact mul_pos hCl hDl

open scoped Classical in
private theorem steadyPolynomial_degree {m : ℕ} (x : State (m + 1))
    (hx : x.IsPositive) (Etot Ftot Stot : ℝ) :
    (steadyPolynomial x Etot Ftot Stot).natDegree = 2 * m + 3 ∧
      0 < (steadyPolynomial x Etot Ftot Stot).leadingCoeff := by
  let A := Polynomial.ofFn (m + 1) (fun j => x.c j / x.e)
  let D := Polynomial.ofFn (m + 1) (fun j => x.d j / x.f)
  let C := Polynomial.ofFn (m + 2) x.s
  have hA : A.natDegree ≤ m := by
    have := Polynomial.ofFn_natDegree_lt (by omega : 1 ≤ m + 1) (fun j => x.c j / x.e)
    change A.natDegree < m + 1 at this
    omega
  have hD : D.natDegree = m :=
    concentrationPolynomial_degree _ (ne_of_gt (div_pos (hx.2.2.1 _) hx.2.2.2.2))
  have hC : C.natDegree = m + 1 := concentrationPolynomial_degree _ (ne_of_gt (hx.1 _))
  have hDl : 0 < D.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hD]
    dsimp [D]
    rw [Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_self m)]
    exact div_pos (hx.2.2.1 _) hx.2.2.2.2
  have hCl : 0 < C.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hC]
    dsimp [C]
    rw [Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_self (m + 1))]
    exact hx.1 _
  exact elimination_degree A D C ((Etot / x.e) / (Ftot / x.f)) (Ftot / x.f)
    x.e x.f Stot hA hD hC hDl hCl

open scoped Classical in
private theorem steadyPolynomial_zero {m : ℕ} (x : State (m + 1)) (hx : x.IsPositive)
    {Etot Ftot Stot : ℝ} (hE : 0 < Etot) (hF : 0 < Ftot) :
    0 < (steadyPolynomial x Etot Ftot Stot).eval 0 := by
  have hr : 0 < (Etot / x.e) / (Ftot / x.f) :=
    div_pos (div_pos hE hx.2.2.2.1) (div_pos hF hx.2.2.2.2)
  simpa [steadyPolynomial, ← Polynomial.coeff_zero_eq_eval_zero] using
    mul_pos (mul_pos (hx.1 0) hr) (div_pos (hx.2.1 0) hx.2.2.2.1)

private theorem negative_root {p : Polynomial ℝ} (h0 : 0 < p.eval 0)
    (hd : Odd p.natDegree) (hl : 0 < p.leadingCoeff) :
    ∃ u : ℝ, u < 0 ∧ p.IsRoot u := by
  have hdeg : 0 < p.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hd.pos
  have hcompdeg : 0 < (p.comp (-Polynomial.X)).degree := by simpa using hdeg
  have hcompl : (p.comp (-Polynomial.X)).leadingCoeff ≤ 0 := by
    rw [Polynomial.comp_neg_X_leadingCoeff_eq, hd.neg_one_pow]
    linarith
  have ht := (p.comp (-Polynomial.X)).tendsto_atBot_of_leadingCoeff_nonpos hcompdeg hcompl
  have ht' : Filter.Tendsto p.eval Filter.atBot Filter.atBot := by
    simpa only [Function.comp_def, Polynomial.eval_comp, Polynomial.eval_neg,
      Polynomial.eval_X, neg_neg]
      using ht.comp Filter.tendsto_neg_atBot_atTop
  have hb : Filter.atBot ≤ Filter.principal (Set.Iic (0 : ℝ)) :=
    Filter.le_principal_iff.mpr (Filter.eventually_le_atBot 0)
  obtain ⟨u, hu, hp⟩ := isPreconnected_Iic.intermediate_value_Iic
    (a := (0 : ℝ)) (by simp) hb p.continuous.continuousOn ht' h0.le
  refine ⟨u, ?_, hp⟩
  exact lt_of_le_of_ne hu (by intro h; subst u; exact h0.ne' hp)

private theorem inadmissible_root {p L : Polynomial ℝ} {r : ℝ}
    (hr : 0 < r) (hp0 : 0 < p.eval 0) (hpr : p.eval r < 0) (hLr : L.eval r ≠ 0)
    (hdeg : 0 < p.degree) (hlc : 0 < p.leadingCoeff)
    (hLzero : ∀ u : ℝ, 0 < u → u ≠ r → L.eval u = 0 → 0 < p.eval u) :
    ∃ u : ℝ, 0 < u ∧ p.IsRoot u ∧ (r - u) * L.eval u < 0 := by
  classical
  have hp : p ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hlc.ne'
  rcases lt_or_gt_of_ne (Ne.symm hLr) with hpos | hneg
  · have ht := p.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlc.le
    obtain ⟨a, ha, hpa⟩ := intermediate_value_Ioi (a := r) p.continuousOn ht hpr
    let R := p.roots.toFinset.filter (fun u => r < u)
    have hR : R.Nonempty := ⟨a, Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hpa), ha⟩⟩
    let b := R.min' hR
    have hb := Finset.min'_mem R hR
    have hbr : r < b := (Finset.mem_filter.mp hb).2
    have hpb : p.IsRoot b := by
      exact (Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hb).1)
    have hLb : 0 < L.eval b := by
      by_contra h
      have hle : L.eval b ≤ 0 := le_of_not_gt h
      have hne : L.eval b ≠ 0 := by
        intro hz
        exact (hLzero b (hr.trans hbr) (ne_of_gt hbr) hz).ne' hpb
      have hlt : L.eval b < 0 := lt_of_le_of_ne hle hne
      obtain ⟨c, hc, hLc⟩ := intermediate_value_Ioo' hbr.le L.continuousOn ⟨hlt, hpos⟩
      have hpc := hLzero c (hr.trans hc.1) (ne_of_gt hc.1) hLc
      obtain ⟨d, hd, hpd⟩ := intermediate_value_Ioo hc.1.le p.continuousOn ⟨hpr, hpc⟩
      have hdR : d ∈ R := by simp [R, Polynomial.mem_roots hp, hpd, hd.1]
      have hbd := Finset.min'_le R d hdR
      exact (not_lt_of_ge hbd) (hd.2.trans hc.2)
    exact ⟨b, hr.trans hbr, hpb, mul_neg_of_neg_of_pos (sub_neg.mpr hbr) hLb⟩
  · obtain ⟨a, ha, hpa⟩ := intermediate_value_Ioo' hr.le p.continuousOn ⟨hpr, hp0⟩
    let R := p.roots.toFinset.filter (fun u => 0 < u ∧ u < r)
    have hR : R.Nonempty := ⟨a, Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hpa), ha⟩⟩
    let b := R.max' hR
    have hb := Finset.max'_mem R hR
    have hb0 : 0 < b := (Finset.mem_filter.mp hb).2.1
    have hbr : b < r := (Finset.mem_filter.mp hb).2.2
    have hpb : p.IsRoot b := by
      exact (Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hb).1)
    have hLb : L.eval b < 0 := by
      by_contra h
      have hle : 0 ≤ L.eval b := le_of_not_gt h
      have hne : L.eval b ≠ 0 := by
        intro hz
        exact (hLzero b hb0 (ne_of_lt hbr) hz).ne' hpb
      have hlt : 0 < L.eval b := lt_of_le_of_ne hle (Ne.symm hne)
      obtain ⟨c, hc, hLc⟩ := intermediate_value_Ioo' hbr.le L.continuousOn ⟨hneg, hlt⟩
      have hpc := hLzero c (hb0.trans hc.1) (ne_of_lt hc.2) hLc
      obtain ⟨d, hd, hpd⟩ := intermediate_value_Ioo' hc.2.le p.continuousOn ⟨hpr, hpc⟩
      have hdR : d ∈ R := by
        simp [R, Polynomial.mem_roots hp, hpd, (hb0.trans hc.1).trans hd.1, hd.2]
      have hdb := Finset.le_max' R d hdR
      exact (not_lt_of_ge hdb) (hc.1.trans hd.1)
    exact ⟨b, hb0, hpb, mul_neg_of_pos_of_neg (sub_pos.mpr hbr) hLb⟩

open Polynomial in
private theorem elimination_double_root (A D C : Polynomial ℝ) (r F e f S : ℝ)
    (hL : A.eval r = r * D.eval r) :
    let L := A - Polynomial.C r * D
    let H := A - X * D
    let P := C * (Polynomial.C r - X) * H +
      Polynomial.C F * X * (Polynomial.C r - X) *
        (Polynomial.C e * A + Polynomial.C f * D) * L -
      Polynomial.C S * X * L * H
    P.IsRoot r ∧ P.derivative.IsRoot r := by
  constructor <;>
    simp [Polynomial.IsRoot, derivative_add, derivative_sub, derivative_mul, hL]

/-- **At most `2n - 1` positive steady states** (Wang–Sontag 2008, Theorem 3). For every `n ≥ 1`,
every choice of the `6n` rate constants with all of them positive, and all positive totals
`Etot`, `Ftot`, `Stot`, the set of states of the `n`-site futile cycle whose concentrations are
all positive, at which the mass-action vector field vanishes, and whose conserved totals are
`(Etot, Ftot, Stot)` has at most `2n - 1` elements (in particular it is finite).

Source: L. Wang, E. D. Sontag, J. Math. Biol. 57 (2008) 29–52, Theorem 3. -/
public theorem encard_positiveSteadyStates_le {n : ℕ} (hn : 1 ≤ n) (κ : Rates n)
    (hkon : ∀ j, 0 < κ.kon j) (hkoff : ∀ j, 0 < κ.koff j) (hkcat : ∀ j, 0 < κ.kcat j)
    (hlon : ∀ j, 0 < κ.lon j) (hloff : ∀ j, 0 < κ.loff j) (hlcat : ∀ j, 0 < κ.lcat j)
    {Etot Ftot Stot : ℝ} (hE : 0 < Etot) (hF : 0 < Ftot) (hS : 0 < Stot) :
    (positiveSteadyStates κ Etot Ftot Stot).encard ≤ (2 * n - 1 : ℕ)
    := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr (by omega : 0 < n)
  have hnat : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [hnat]
  by_cases hnonempty : (positiveSteadyStates κ Etot Ftot Stot).Nonempty
  · obtain ⟨x, hx⟩ := hnonempty
    let p := steadyPolynomial x Etot Ftot Stot
    let A := Polynomial.ofFn (m + 1) (fun j => x.c j / x.e)
    let D := Polynomial.ofFn (m + 1) (fun j => x.d j / x.f)
    let C := Polynomial.ofFn (m + 2) x.s
    let r := (Etot / x.e) / (Ftot / x.f)
    let L := A - Polynomial.C r * D
    let g : State (m + 1) → ℝ := fun y => (y.e / y.f) / (x.e / x.f)
    have hr : 0 < r := div_pos (div_pos hE hx.1.2.2.2.1) (div_pos hF hx.1.2.2.2.2)
    have hinj : Set.InjOn g (positiveSteadyStates κ Etot Ftot Stot) := by
      intro y hy z hz h
      have hratio : y.e / y.f = z.e / z.f :=
        (div_left_inj₀ (ne_of_gt (div_pos hx.1.2.2.2.1 hx.1.2.2.2.2))).mp h
      exact same_ratio_same_state hkoff hkcat hlon hloff hlcat hz hy hratio
    have hg (y : State (m + 1)) (hy : y ∈ positiveSteadyStates κ Etot Ftot Stot) :
        0 < g y ∧ p.IsRoot (g y) ∧ 0 ≤ (r - g y) * L.eval (g y) := by
      have h := steadyPolynomial_constraints hkoff hkcat hlon hloff hlcat hF hx hy
      refine ⟨div_pos (div_pos hy.1.2.2.2.1 hy.1.2.2.2.2)
        (div_pos hx.1.2.2.2.1 hx.1.2.2.2.2), h.1, ?_⟩
      simpa only [L, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] using h.2
    have hd := steadyPolynomial_degree x hx.1 Etot Ftot Stot
    have hp : p ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hd.2.ne'
    have hdegree : p.natDegree = 2 * m + 3 := hd.1
    have hdegreepos : 0 < p.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
    have hp0 := steadyPolynomial_zero x hx.1 hE hF (Stot := Stot)
    obtain ⟨a, ha, hpa⟩ := negative_root hp0 (by rw [hdegree]; exact ⟨m + 1, by omega⟩) hd.2
    let Z := p.roots.toFinset
    have haZ : a ∈ Z := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hpa)
    have hZcard : Z.card ≤ p.roots.card := Multiset.toFinset_card_le _
    have hrootscard : p.roots.card ≤ 2 * m + 3 := by
      simpa [hdegree] using Polynomial.card_roots' p
    have hbound (T : Finset ℝ)
        (hT : ∀ y ∈ positiveSteadyStates κ Etot Ftot Stot, g y ∈ T)
        (hcard : T.card ≤ 2 * m + 1) :
        (positiveSteadyStates κ Etot Ftot Stot).encard ≤ (2 * m + 1 : ℕ) := by
      have h := Set.encard_le_encard_of_injOn
        (t := (T : Set ℝ)) (fun y hy => hT y hy) hinj
      rw [Set.encard_coe_eq_coe_finsetCard] at h
      exact h.trans (Nat.cast_le.mpr hcard)
    by_cases hLr : L.eval r = 0
    · have heq : A.eval r = r * D.eval r := by
        simp only [L, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hLr
        exact sub_eq_zero.mp hLr
      have hdouble : p.IsRoot r ∧ p.derivative.IsRoot r :=
        elimination_double_root A D C r (Ftot / x.f) x.e x.f Stot heq
      have hm : 1 < p.rootMultiplicity r :=
        (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp).mpr hdouble
      have hnodup : ¬ p.roots.Nodup := by
        intro h
        have hcount := Multiset.nodup_iff_count_le_one.mp h r
        rw [Polynomial.count_roots] at hcount
        omega
      have hlt : Z.card < p.roots.card := by
        have hne : Z.card ≠ p.roots.card := fun h =>
          hnodup (Multiset.toFinset_card_eq_card_iff_nodup.mp h)
        omega
      apply hbound (Z.erase a)
      · intro y hy
        have h := hg y hy
        exact Finset.mem_erase.mpr ⟨by linarith, Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots hp).mpr h.2.1)⟩
      · have herase := Finset.card_erase_of_mem haZ
        omega
    · have hpr : p.eval r = -Stot * r * (L.eval r) ^ 2 := by
        dsimp only [p, steadyPolynomial, L]
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        ring
      have hprneg : p.eval r < 0 := by
        rw [hpr]
        have h := mul_pos (mul_pos hS hr) (sq_pos_of_ne_zero hLr)
        nlinarith only [h]
      have hLzero (u : ℝ) (hu : 0 < u) (hur : u ≠ r) (hLu : L.eval u = 0) :
          0 < p.eval u := by
        have heq : A.eval u = r * D.eval u := by
          simp only [L, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hLu
          exact sub_eq_zero.mp hLu
        have hCpos : 0 < C.eval u := concentrationPolynomial_positive x.s hx.1.1 hu
        have hDpos : 0 < D.eval u := concentrationPolynomial_positive
          (fun j => x.d j / x.f) (fun j => div_pos (hx.1.2.2.1 j) hx.1.2.2.2.2) hu
        have hsquare : 0 < (r - u) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hur.symm)
        change 0 < (steadyPolynomial x Etot Ftot Stot).eval u
        simp only [steadyPolynomial, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        change 0 < C.eval u * (r - u) * (A.eval u - u * D.eval u) +
          (Ftot / x.f) * u * (r - u) * (x.e * A.eval u + x.f * D.eval u) *
            (A.eval u - r * D.eval u) -
          Stot * u * (A.eval u - r * D.eval u) * (A.eval u - u * D.eval u)
        rw [heq]
        convert mul_pos (mul_pos hCpos hDpos) hsquare using 1; ring
      obtain ⟨b, hb, hpb, hbad⟩ := inadmissible_root hr hp0 hprneg hLr hdegreepos hd.2 hLzero
      have hbZa : b ∈ Z.erase a := Finset.mem_erase.mpr
        ⟨by linarith, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hpb)⟩
      apply hbound ((Z.erase a).erase b)
      · intro y hy
        have h := hg y hy
        apply Finset.mem_erase.mpr
        constructor
        · intro heq
          rw [heq] at h
          exact not_lt_of_ge h.2.2 hbad
        · exact Finset.mem_erase.mpr ⟨by linarith, Multiset.mem_toFinset.mpr
            ((Polynomial.mem_roots hp).mpr h.2.1)⟩
      · have herasea := Finset.card_erase_of_mem haZ
        have heraseb := Finset.card_erase_of_mem hbZa
        omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hnonempty]
    simp

end WantedExt.Biology.Biophysics.FutileCycleSteadyStatesWanted
