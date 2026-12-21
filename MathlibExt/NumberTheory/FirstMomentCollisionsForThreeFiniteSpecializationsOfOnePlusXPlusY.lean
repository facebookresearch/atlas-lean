/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # First moment collisions for three finite specializations of one plus x plus y -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def n : Fin 3 → ℕ :=
  ![31, 73, 127]

private def tri (d : ℕ) : Finset (ℕ × ℕ) :=
  ((range (d + 1)) ×ˢ (range (d + 1))).filter (fun v ↦ v.1 + v.2 ≤ d)

private def wt (d : ℕ) (v : ℕ × ℕ) : ℕ :=
  d.choose v.1 * (d - v.1).choose v.2

private def res (m k : ℕ) (v : ℕ × ℕ) : ℕ :=
  (v.1 + k * v.2) % m

private def full (d : ℕ) : ℕ :=
  ∑ v ∈ tri d, (wt d v) ^ 2

private def folded (d m k : ℕ) : ℕ :=
  ∑ r ∈ range m, (∑ v ∈ (tri d).filter (fun v ↦ res m k v = r), wt d v) ^ 2

private def lastD : Fin 3 → ℕ :=
  ![6, 9, 13]

private def tops : Fin 3 → Finset ℕ :=
  ![{ 6, 26 }, { 9, 17, 31, 33, 41, 43, 57, 65 }, { 20, 108 }]

private def hist : Fin 3 → Fin 14 → ℕ :=
  ![![0, 0, 3, 6, 6, 12, 2, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 3, 6, 6, 12, 6, 18, 12, 8, 0, 0, 0, 0],
    ![0, 0, 3, 6, 6, 12, 6, 18, 12, 18, 12, 30, 0, 2]]

private def extra (i : Fin 3) (k : ℕ) : ℕ :=
  if i = 0 then 36 else if i = 1 then (if k = 9 ∨ k = 65 then 54 else 324) else 10296

private def t0 : Array ℕ :=
  #[0, 0, 2, 3, 4, 5, 6, 5, 4, 5, 4, 3, 5, 5, 5, 3, 2, 3, 5, 5, 5, 3, 4, 5, 4, 5, 6, 5, 4, 3,
    2]

private def t1 : Array ℕ :=
  #[0, 0, 2, 3, 4, 5, 6, 7, 8, 9, 8, 7, 7, 6, 8, 5, 7, 9, 5, 4, 7, 7, 8, 7, 4, 3, 5, 8, 8, 6,
    5, 9, 7, 9, 7, 5, 3, 2, 3, 5, 7, 9, 7, 9, 5, 6, 8, 8, 5, 3, 4, 7, 8, 7, 7, 4, 5, 9, 7, 5,
    8, 6, 7, 7, 8, 9, 8, 7, 6, 5, 4, 3, 2]

private def t2 : Array ℕ :=
  #[0, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 11, 10, 10, 9, 8, 9, 8, 7, 13, 7, 6, 11, 11, 7, 5,
    8, 11, 9, 11, 7, 4, 5, 9, 11, 9, 7, 11, 10, 10, 7, 4, 3, 5, 8, 11, 11, 8, 11, 9, 5, 6, 11,
    10, 7, 11, 9, 11, 11, 9, 7, 5, 3, 2, 3, 5, 7, 9, 11, 11, 9, 11, 7, 10, 11, 6, 5, 9, 11, 8,
    11, 11, 8, 5, 3, 4, 7, 10, 10, 11, 7, 9, 11, 9, 5, 4, 7, 11, 9, 11, 8, 5, 7, 11, 11, 6, 7,
    13, 7, 8, 9, 8, 9, 10, 10, 11, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2]

private def t (i : Fin 3) (k : ℕ) : ℕ :=
  ((![t0, t1, t2] i)[k]!)

private def inject (d m k : ℕ) : Prop :=
  ∀ a ∈ tri d, ∀ b ∈ tri d, res m k a = res m k b → a = b

private theorem eqMoment (d m k : ℕ) (h : inject d m k) (hm : 0 < m) :
    folded d m k = full d := by
  have each (r : ℕ) :
    (∑ v ∈ (tri d).filter (fun v ↦ res m k v = r), wt d v) ^ 2 =
      ∑ v ∈ (tri d).filter (fun v ↦ res m k v = r), (wt d v) ^ 2 := by
    let s : Finset (ℕ × ℕ) := (tri d).filter (fun v ↦ res m k v = r);
    change (∑ v ∈ s, wt d v) ^ 2 = ∑ v ∈ s, (wt d v) ^ 2
    by_cases empty : s = ∅
    · simp [empty]
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr empty; have ea := mem_filter.mp ha
      have ne (b : ℕ × ℕ) (hb : b ∈ s) (bn : b ≠ a) : False :=
        bn (h b (mem_filter.mp hb).1 a ea.1 ((mem_filter.mp hb).2.trans ea.2.symm))
      rw [sum_eq_single_of_mem a ha (fun b hb h ↦ (ne b hb h).elim),
        sum_eq_single_of_mem a ha (fun b hb h ↦ (ne b hb h).elim)]
  unfold folded full; simp_rw [each]; apply sum_fiberwise_of_maps_to; intro v _;
  exact mem_range.mpr (Nat.mod_lt _ hm)

private theorem mono (d e m k : ℕ) (le : d ≤ e) (h : inject e m k) : inject d m k := by
  have sub : tri d ⊆ tri e := by
    intro v hv
    simp only [tri, mem_filter, mem_product, mem_range] at hv ⊢; omega
  intro a ha b hb; exact h a (sub ha) b (sub hb)

private def check (i : Fin 3) (k : ℕ) : Prop :=
  let d := t i k;
  let m := n i;
  0 < d ∧
    d ≤ lastD i ∧
      (d = lastD i ↔ k ∈ tops i) ∧
        inject (d - 1) m k ∧
          full d < folded d m k ∧ (k ∈ tops i → folded d m k = full d + extra i k)

private instance dInj (d m k : ℕ) : Decidable (inject d m k) := by
  unfold inject
  infer_instance

private def check0 (k : ℕ) : Prop :=
  2 ≤ k → check 0 k

private theorem known0C0 : ∀ t : Fin 4, check0 (0 + t.val) := by
  unfold check0 check
  decide +kernel

private theorem known0C1 : ∀ t : Fin 4, check0 (4 + t.val) := by
  unfold check0 check
  decide +kernel

private theorem known0C2 : ∀ t : Fin 4, check0 (8 + t.val) := by
  unfold check0 check
  decide +kernel

private theorem known0C3 : ∀ t : Fin 4, check0 (12 + t.val) := by
  unfold check0 check
  decide +kernel

private theorem known0C4 : ∀ t : Fin 4, check0 (16 + t.val) := by
  unfold check0 check
  decide +kernel

private theorem known0C5 : ∀ t : Fin 4, check0 (20 + t.val) := by
  unfold check0 check
  decide +kernel

private theorem known0C6 : ∀ t : Fin 4, check0 (24 + t.val) := by
  unfold check0 check
  decide +kernel

private theorem known0C7 : ∀ t : Fin 3, check0 (28 + t.val) := by
  unfold check0 check
  decide +kernel

private theorem known0 (n : ℕ) (hn : n ≤ 30) : check0 n := by
  by_cases high : 28 ≤ n
  · let t : Fin 3 := ⟨n - 28, by omega⟩; have e : 28 + t.val = n := by dsimp [t]; omega
    exact e ▸ known0C7 t
  let b : Fin 7 := ⟨n / 4, by omega⟩; let t : Fin 4 := Fin.ofNat 4 n;
  have h : ∀ b : Fin 7, check0 (4 * b.val + t.val) := by
    intro b; fin_cases b
    · exact known0C0 t
    · exact known0C1 t
    · exact known0C2 t
    · exact known0C3 t
    · exact known0C4 t
    · exact known0C5 t
    · exact known0C6 t
  have e : 4 * b.val + t.val = n := by change 4 * (n / 4) + n % 4 = n; omega
  exact e ▸ h b

private def check1 (k : ℕ) : Prop :=
  2 ≤ k → check 1 k

private theorem known1C0 : ∀ t : Fin 4, check1 (0 + t.val) := by
  unfold check1 check
  decide +kernel

private theorem known1C1 : ∀ t : Fin 4, check1 (4 + t.val) := by
  unfold check1 check
  decide +kernel

private theorem known1C2 : ∀ t : Fin 4, check1 (8 + t.val) := by
  unfold check1 check
  decide +kernel

private theorem known1C3 : ∀ t : Fin 4, check1 (12 + t.val) := by
  unfold check1 check
  decide +kernel

private theorem known1C4 : ∀ t : Fin 4, check1 (16 + t.val) := by
  unfold check1 check
  decide +kernel

private theorem known1C5 : ∀ t : Fin 4, check1 (20 + t.val) := by
  unfold check1 check
  decide +kernel

private theorem known1C6 : ∀ t : Fin 4, check1 (24 + t.val) := by
  unfold check1 check
  decide +kernel

private theorem known1C7 : ∀ t : Fin 4, check1 (28 + t.val) := by
  unfold check1 check
  decide +kernel

private theorem known1C8 : ∀ t : Fin 4, check1 (32 + t.val) := by
  unfold check1 check
  decide +kernel

private theorem known1C9 : ∀ t : Fin 4, check1 (36 + t.val) := by
  unfold check1 check
  decide +kernel

private theorem known1C10 : ∀ t : Fin 4, check1 (40 + t.val) := by
  unfold check1 check
  decide +kernel

private theorem known1C11 : ∀ t : Fin 4, check1 (44 + t.val) := by
  unfold check1 check
  decide +kernel

private theorem known1C12 : ∀ t : Fin 4, check1 (48 + t.val) := by
  unfold check1 check
  decide +kernel

private theorem known1C13 : ∀ t : Fin 4, check1 (52 + t.val) := by
  unfold check1 check
  decide +kernel

private theorem known1C14 : ∀ t : Fin 4, check1 (56 + t.val) := by
  unfold check1 check
  decide +kernel

private theorem known1C15 : ∀ t : Fin 4, check1 (60 + t.val) := by
  unfold check1 check
  decide +kernel

private theorem known1C16 : ∀ t : Fin 4, check1 (64 + t.val) := by
  unfold check1 check
  decide +kernel

private theorem known1C17 : ∀ t : Fin 4, check1 (68 + t.val) := by
  unfold check1 check
  decide +kernel

private theorem known1C18 : ∀ t : Fin 1, check1 (72 + t.val) := by
  unfold check1 check
  decide +kernel

private theorem known1 (n : ℕ) (hn : n ≤ 72) : check1 n := by
  by_cases high : 72 ≤ n
  · let t : Fin 1 := ⟨n - 72, by omega⟩; have e : 72 + t.val = n := by dsimp [t]; omega
    exact e ▸ known1C18 t
  let b : Fin 18 := ⟨n / 4, by omega⟩; let t : Fin 4 := Fin.ofNat 4 n;
  have h : ∀ b : Fin 18, check1 (4 * b.val + t.val) := by
    intro b; fin_cases b
    · exact known1C0 t
    · exact known1C1 t
    · exact known1C2 t
    · exact known1C3 t
    · exact known1C4 t
    · exact known1C5 t
    · exact known1C6 t
    · exact known1C7 t
    · exact known1C8 t
    · exact known1C9 t
    · exact known1C10 t
    · exact known1C11 t
    · exact known1C12 t
    · exact known1C13 t
    · exact known1C14 t
    · exact known1C15 t
    · exact known1C16 t
    · exact known1C17 t
  have e : 4 * b.val + t.val = n := by change 4 * (n / 4) + n % 4 = n; omega
  exact e ▸ h b

private def check2 (k : ℕ) : Prop :=
  2 ≤ k → check 2 k

private theorem known2C0 : ∀ t : Fin 4, check2 (0 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C1 : ∀ t : Fin 4, check2 (4 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C2 : ∀ t : Fin 4, check2 (8 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C3 : ∀ t : Fin 4, check2 (12 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C4 : ∀ t : Fin 4, check2 (16 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C5 : ∀ t : Fin 4, check2 (20 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C6 : ∀ t : Fin 4, check2 (24 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C7 : ∀ t : Fin 4, check2 (28 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C8 : ∀ t : Fin 4, check2 (32 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C9 : ∀ t : Fin 4, check2 (36 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C10 : ∀ t : Fin 4, check2 (40 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C11 : ∀ t : Fin 4, check2 (44 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C12 : ∀ t : Fin 4, check2 (48 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C13 : ∀ t : Fin 4, check2 (52 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C14 : ∀ t : Fin 4, check2 (56 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C15 : ∀ t : Fin 4, check2 (60 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C16 : ∀ t : Fin 4, check2 (64 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C17 : ∀ t : Fin 4, check2 (68 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C18 : ∀ t : Fin 4, check2 (72 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C19 : ∀ t : Fin 4, check2 (76 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C20 : ∀ t : Fin 4, check2 (80 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C21 : ∀ t : Fin 4, check2 (84 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C22 : ∀ t : Fin 4, check2 (88 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C23 : ∀ t : Fin 4, check2 (92 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C24 : ∀ t : Fin 4, check2 (96 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C25 : ∀ t : Fin 4, check2 (100 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C26 : ∀ t : Fin 4, check2 (104 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C27 : ∀ t : Fin 4, check2 (108 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C28 : ∀ t : Fin 4, check2 (112 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C29 : ∀ t : Fin 4, check2 (116 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C30 : ∀ t : Fin 4, check2 (120 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2C31 : ∀ t : Fin 3, check2 (124 + t.val) := by
  unfold check2 check
  decide +kernel

private theorem known2 (n : ℕ) (hn : n ≤ 126) : check2 n := by
  by_cases high : 124 ≤ n
  · let t : Fin 3 := ⟨n - 124, by omega⟩; have e : 124 + t.val = n := by dsimp [t]; omega
    exact e ▸ known2C31 t
  let b : Fin 31 := ⟨n / 4, by omega⟩; let t : Fin 4 := Fin.ofNat 4 n;
  have h : ∀ b : Fin 31, check2 (4 * b.val + t.val) := by
    intro b; fin_cases b
    · exact known2C0 t
    · exact known2C1 t
    · exact known2C2 t
    · exact known2C3 t
    · exact known2C4 t
    · exact known2C5 t
    · exact known2C6 t
    · exact known2C7 t
    · exact known2C8 t
    · exact known2C9 t
    · exact known2C10 t
    · exact known2C11 t
    · exact known2C12 t
    · exact known2C13 t
    · exact known2C14 t
    · exact known2C15 t
    · exact known2C16 t
    · exact known2C17 t
    · exact known2C18 t
    · exact known2C19 t
    · exact known2C20 t
    · exact known2C21 t
    · exact known2C22 t
    · exact known2C23 t
    · exact known2C24 t
    · exact known2C25 t
    · exact known2C26 t
    · exact known2C27 t
    · exact known2C28 t
    · exact known2C29 t
    · exact known2C30 t
  have e : 4 * b.val + t.val = n := by change 4 * (n / 4) + n % 4 = n; omega
  exact e ▸ h b

private theorem tested (i : Fin 3) (k : ℕ) (h : 2 ≤ k) (lt : k < n i) : check i k := by
  fin_cases i
  · exact known0 k (by change k < 31 at lt; omega) h
  · exact known1 k (by change k < 73 at lt; omega) h
  · exact known2 k (by change k < 127 at lt; omega) h

/-- **First moment collisions for three finite specializations of one plus x plus y**

In $(1+x+y)^d$ give the term $x^a y^b$ its multinomial coefficient. For $n=31,73,127$
substitute $y=x^k$ and impose $x^n=1$. Let $t(k)$ be the first positive degree at which
the sum of squared coefficients strictly increases, with $2\le k < n$. The largest $t(k)$
for these moduli is respectively 6, 9, and 13.

At 31 the maximizing slopes are 6 and 26, both with excess 36. At 73 they are
$9,17,31,33,41,43,57,65$; the excess is 54 at 9 and 65 and 324 at the other six. At 127
only 20 and 108 maximize the first degree, both with excess 10296. The theorem also counts
the slopes at each first degree. This is a finite coefficient moment rather than a claim
about the logarithmic Mahler measure.

Source: Andrew Granville, [Computation at the Heart of Mathematics: Celebrating the Work of David Boyd](https://dms.umontreal.ca/~andrew/PDF/boyd.pdf#page=2),
PIMS Magazine 9(1) (Summer 2005), pp. 1–2 of the author's copy, for the specialization $1+x+y$
to $1+x+x^k$. The finite cyclic comparisons are derived here. -/
public theorem first_moment_collisions_for_three_finite_specializations_of_one_plus_x_plus_y :
    let n : Fin 3 → ℕ := ![31, 73, 127]
    let tri (d : ℕ) : Finset (ℕ × ℕ) :=
      ((range (d + 1)) ×ˢ (range (d + 1))).filter (fun v ↦ v.1 + v.2 ≤ d)
    let wt (d : ℕ) (v : ℕ × ℕ) : ℕ := d.choose v.1 * (d - v.1).choose v.2
    let res (m k : ℕ) (v : ℕ × ℕ) : ℕ := (v.1 + k * v.2) % m
    let full (d : ℕ) : ℕ := ∑ v ∈ tri d, (wt d v) ^ 2
    let folded (d m k : ℕ) : ℕ :=
      ∑ r ∈ range m, (∑ v ∈ (tri d).filter (fun v ↦ res m k v = r), wt d v) ^ 2
    let lastD : Fin 3 → ℕ := ![6, 9, 13]
    let tops : Fin 3 → Finset ℕ :=
      ![{ 6, 26 }, { 9, 17, 31, 33, 41, 43, 57, 65 }, { 20, 108 }]
    let hist : Fin 3 → Fin 14 → ℕ :=
      ![![0, 0, 3, 6, 6, 12, 2, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 3, 6, 6, 12, 6, 18, 12, 8, 0, 0, 0, 0],
        ![0, 0, 3, 6, 6, 12, 6, 18, 12, 18, 12, 30, 0, 2]]
    let extra (i : Fin 3) (k : ℕ) : ℕ :=
      if i = 0 then 36 else if i = 1 then (if k = 9 ∨ k = 65 then 54 else 324) else 10296
    ∃ t : Fin 3 → ℕ → ℕ,
      (∀ i : Fin 3,
          ∀ k : ℕ,
            2 ≤ k →
              k < n i →
                0 < t i k ∧
                  t i k ≤ lastD i ∧
                    full (t i k) < folded (t i k) (n i) k ∧
                      (∀ d < t i k, folded d (n i) k = full d) ∧
                        (t i k = lastD i ↔ k ∈ tops i) ∧
                          (k ∈ tops i → folded (t i k) (n i) k = full (t i k) + extra i k)) ∧
        ∀ i : Fin 3,
          ∀ j : Fin 14, ((Ico 2 (n i)).filter (fun k ↦ t i k = j.val)).card = hist i j := by
  intro n tri wt res full folded lastD tops hist extra
  refine ⟨t, ?_, ?_⟩
  · intro i k hk lt; obtain ⟨p, b, eq, inj, disc, endC⟩ := tested i k hk lt;
    refine ⟨p, b, disc, ?_, eq, endC⟩
    intro d h; exact eqMoment d (n i) k (mono d (t i k - 1) _ _ (by omega) inj) (by omega)
  · exact
      (by decide +kernel :
        ∀ i : Fin 3,
          ∀ j : Fin 14,
            ((Ico 2 (MetaMathlibExt.n i)).filter (fun k ↦ t i k = j.val)).card =
              MetaMathlibExt.hist i j)

end MetaMathlibExt
