/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! # Searching for a duplicated record with unknown spacing -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TwoGapInspectionRoster
open Finset

/-- **Escape on a pair of file addresses.** One means the address is left unread
and zero means it is checked. Two copies lie at $i$ and $i+d$ on a periodic roster.
The record escapes precisely when both sites are unread. For an inspection plan
chosen at random in advance, average this indicator against its plan probabilities.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, specifies independent
randomization. The two copies and inspection convention are defined here. -/
def escape (u : ℕ → ℕ) (i d : ℕ) := u i * u (i + d)

/-- **Unknown copy spacing costs exactly one sixth in worst-case escape probability.**
On a circle of $4m$ addresses with $m>0$, every inspection checks exactly half.
An opposing placement can choose any starting site and a gap of one or two. Any
finite lottery of inspections bounding every such escape probability by $r$ must
have $r≥1/6$. Six equally likely periodic plans attain equality for every pair.
If the gap is specified beforehand, one deterministic plan instead detects every
placement. The same half-roster budget applies to all these comparisons.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, describes mixed
choices. The roster plans and the common lower bound are derived here. -/
theorem guarantee (m : ℕ) (live : 0 < m) : let N := 4 * m
    let legal := fun u : ℕ → ℕ => (∀ i, u (N + i)=u i) ∧ (∀ i, u i≤1) ∧ ∑ i ∈ range N, u i=2 * m
    (∀ {J : Type*} [Fintype J] (w : J → ℝ) (u : J → ℕ → ℕ) (r : ℝ),
      (∀ j, 0≤w j ∧ legal (u j)) → (∑ j, w j)=1 →
        (∀ i<N,∀ d ∈ Set.Icc 1 2, (∑ j, w j * escape (u j) i d)≤r) → 1 / 6≤r) ∧
      ∃ u : Fin 6 → ℕ → ℕ, (∀ j, legal (u j)) ∧
        (∀ i,∀ d ∈ Set.Icc 1 2, (∑ j, escape (u j) i d)=1) ∧
        ∀ d ∈ Set.Icc 1 2,∃ j,∀ i, escape (u j) i d=0 := by
  intro N legal
  have shift (f : ℕ → ℕ) (wrap : f N=f 0) : (∑ i ∈ range N, f (i + 1))=∑ i ∈ range N, f i := by
    have id := sum_range_succ' f N; rw [sum_range_succ, wrap] at id; omega
  have cover u (hu : legal u) :
      2 * m≤2 * (∑ i ∈ range N, escape u i 1)+∑ i ∈ range N, escape u i 2 := by
    obtain ⟨wrap, bit, half⟩ := hu
    have r0 : u N=u 0 := by simpa using wrap 0
    have r1 : u (N + 1)=u 1 := wrap 1
    have a := shift u r0; have b := shift (fun i => u (i + 1)) r1
    have c := shift (fun i => escape u i 1) (by dsimp [escape]; rw [r0, r1])
    have triple i : u i + u (i + 1) + u (i + 2)≤
        1 + escape u i 1 + escape u (i + 1) 1 + escape u i 2 := by
      dsimp [escape]; have x := bit i; have y := bit (i + 1); have z := bit (i + 2)
      interval_cases a : u i <;> interval_cases b : u (i + 1) <;>
        interval_cases c : u (i + 2) <;> omega
    have total := sum_le_sum (s := range N) fun i _ => triple i
    simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one] at total
    change (∑ i ∈ range N, u (i + 2))=∑ i ∈ range N, u (i + 1) at b
    change (∑ i ∈ range N, escape u (i + 1) 1)=∑ i ∈ range N, escape u i 1 at c
    rw [b, a, half, c] at total; dsimp [N] at total ⊢; omega
  constructor
  · intro J _ w u r good norm bounds
    have cap d (hd : d ∈ Set.Icc 1 2) :
        (∑ j, w j * (∑ i ∈ range N, (escape (u j) i d : ℝ)))≤N * r := by
      have tot := sum_le_sum (s := range N) fun i hi => bounds i (mem_range.mp hi) d hd
      simp only [sum_const, card_range, nsmul_eq_mul] at tot
      simp_rw [mul_sum]; rw [sum_comm]; exact tot
    have indiv j : (2 : ℝ) * m≤2 * (∑ i ∈ range N, (escape (u j) i 1 : ℝ))+
        ∑ i ∈ range N, (escape (u j) i 2 : ℝ) := by exact_mod_cast cover _ (good j).2
    have eq j : w j * (2 * (∑ i ∈ range N, (escape (u j) i 1 : ℝ))+
          ∑ i ∈ range N, (escape (u j) i 2 : ℝ))=
        2 * (w j * (∑ i ∈ range N, (escape (u j) i 1 : ℝ)))+
          w j * (∑ i ∈ range N, (escape (u j) i 2 : ℝ)) := by ring
    have lo := sum_le_sum (s := (univ : Finset J)) fun j _ =>
      mul_le_mul_of_nonneg_left (indiv j) (good j).1
    simp_rw [eq] at lo; rw [← sum_mul, norm, sum_add_distrib,← mul_sum] at lo
    have c1 := cap 1 ⟨by decide, by decide⟩; have c2 := cap 2 ⟨by decide, by decide⟩
    dsimp [N] at c1 c2; push_cast at c1 c2
    by_contra! lt; have pos : 0<(m : ℝ) := by exact_mod_cast live
    nlinarith only [lo, c1, c2, mul_pos pos (sub_pos.mpr lt)]
  · let u := fun (j : Fin 6) (i : ℕ) => if j.val<4 then
        (if (i + j.val) % 4<2 then 1 else 0) else (if (i + j.val) % 2=0 then 1 else 0 : ℕ)
    have per j i : u j (4 + i)=u j i := by dsimp [u]; split_ifs <;> omega
    have rep j a i : u j (4 * a + i)=u j i := by
      induction a with
      | zero => simp
      | succ a ih => rwa [show 4 * (a + 1) + i=4 + (4 * a + i) by omega, per]
    have four j (i : ℕ) : u j i + u j (i + 1) + u j (i + 2) + u j (i + 3)=2 := by
      have eq (z : ℕ) : u j (i + z)=u j (i % 4 + z) := by
        rw [show i + z=4 * (i / 4) + (i % 4 + z) by omega, rep]
      have a := eq 0; simp only [add_zero] at a; rw [a, eq 1, eq 2, eq 3]
      have residue : i % 4<4 := Nat.mod_lt _ (by decide)
      interval_cases v : i % 4 <;> fin_cases j <;> dsimp [u]
    have sz j a : (∑ i ∈ range (4 * a), u j i)=2 * a := by
      induction a with
      | zero => simp
      | succ a ih => rw [Nat.mul_succ]; repeat rw [sum_range_succ]
                     have step := four j (4 * a); omega
    refine ⟨u, fun j => ⟨rep j m, fun i => by dsimp [u]; split_ifs <;> omega, sz j m⟩, ?_, ?_⟩
    · intro i d hd; have n1 := hd.1; have n2 := hd.2
      have eq j z : u j (i + z)=u j (i % 4 + z) := by
        rw [show i + z=4 * (i / 4) + (i % 4 + z) by omega, rep]
      have base j : u j i=u j (i % 4) := by simpa using eq j 0
      dsimp only [escape]; simp_rw [base, eq _ d]
      have res : i % 4<4 := Nat.mod_lt _ (by decide)
      interval_cases t : i % 4 <;> interval_cases d <;> dsimp [u] <;> decide
    · intro d hd; have l := hd.1; have h := hd.2
      interval_cases d
      · refine ⟨4, ?_⟩; intro i; dsimp [u, escape]; split_ifs <;> omega
      · refine ⟨0, ?_⟩; intro i; dsimp [u, escape]; split_ifs <;> omega

end MathlibExt.GameTheory.TwoGapInspectionRoster
