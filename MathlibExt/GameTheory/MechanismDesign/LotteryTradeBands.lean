/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Which price probabilities are fixed by a bilateral trade guarantee? -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.LotteryTradeBands
open Finset

/-- **Protection of all bilateral price bands by one lottery on a grid.** In scenario
$[i,j)$ a trade goes through precisely at prices $i$ through $j-1$, for gain $1/w_{ij}$.
A common distribution guarantees gain $1/H$ when each such interval contains at least
$w_{ij}/H$ of the price probability. The weights used in all these constraints are the
same; a price tailored to the realized scenario is not available.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 2.2.1, p. 37, describes safety
values. The grid and the participation intervals of the trades are defined here. -/
def protects (n : ℕ) (w : ℕ → ℕ → ℝ) (p : ℕ → ℝ) (H : ℝ) :=
  (∀ i<n, 0≤p i) ∧ (∑ i ∈ range n, p i)=1 ∧ ∀ i j, i<j → j≤n →
    w i j≤H * ((∑ h ∈ range j, p h) - (∑ h ∈ range i, p h))

/-- **Two tight partition certificates give the full price-cut freedom.** Take the
forward maximum prefix weights $L$ and $U=H-G$, where $G$ gives backward maximum
suffix weights. The hypotheses are the defining Bellman inequalities and attaining
predecessors or successors; the value $1/H$ is the input benchmark, not an output.
At a cut $k$, cumulative price probability at this guarantee ranges over exactly
$[L_k/H,U_k/H]$. Two fixed laws simultaneously realize the respective bounds at all
cuts. Thus observing the gain guarantee fixes a price-cut probability exactly when the
two certificates meet there. An intermediate mass at any chosen cut is attainable by
a lottery still meeting the requirements on *every* trade band.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 2.2.1, p. 37, concerns worst-case
payoffs. The range of distributions supporting a given benchmark is determined here. -/
theorem cutFreedom (n : ℕ) (w : ℕ → ℕ → ℝ) (H : ℝ) (L U : ℕ → ℝ) (pos : 0 < H)
    (weight : ∀ i j, i < j → j ≤ n → 0 < w i j)
    (ends : L 0 = 0 ∧ U 0 = 0 ∧ L n = H ∧ U n = H)
    (edge : ∀ i j, i < j → j ≤ n → L i + w i j ≤ L j ∧ U i + w i j ≤ U j)
    (forward : ∀ j, 0 < j → j ≤ n → ∃ i < j, L j = L i + w i j)
    (backward : ∀ i < n, ∃ j, i < j ∧ j ≤ n ∧ U i = U j - w i j) :
    let C := fun (p : ℕ → ℝ) k => ∑ i ∈ range k, p i
    (∃ lo hi : ℕ → ℝ, protects n w lo H ∧ protects n w hi H ∧
      ∀ k≤n, C lo k=L k / H ∧ C hi k=U k / H) ∧
      ∀ k≤n,∀ a : ℝ, (∃ p, protects n w p H ∧ C p k=a) ↔ a ∈ Set.Icc (L k / H) (U k / H) := by
  intro C
  have build (F : ℕ → ℝ) (z : F 0=0) (last : F n=H)
      (steps : ∀ i j, i<j → j≤n → F i + w i j≤F j) :
      ∃ p, protects n w p H ∧ ∀ k, C p k=F k / H := by
    let p := fun i => (F (i + 1) - F i) / H
    have sum k : C p k=F k / H := by
      induction k with
      | zero => simp [C, z]
      | succ k ih =>
        change (∑ i ∈ range (k + 1), p i)=_; rw [sum_range_succ]
        change C p k + p k=_; rw [ih]; dsimp [p]; ring
    refine ⟨p,⟨?_, by change C p n=1; rw [sum, last, div_self pos.ne'], ?_⟩, sum⟩
    · intro i hi; apply div_nonneg _ pos.le
      linarith only [steps i (i + 1) (by omega) (by omega), weight i (i + 1) (by omega) (by omega)]
    · intro i j lt jn; change w i j≤H * (C p j - C p i)
      rw [sum, sum,← sub_div, mul_div_cancel₀ _ pos.ne']
      linarith only [steps i j lt jn]
  obtain ⟨p, hp, pc⟩ := build L ends.1 ends.2.2.1 (fun i j a b => (edge i j a b).1)
  obtain ⟨q, hq, qc⟩ := build U ends.2.1 ends.2.2.2 (fun i j a b => (edge i j a b).2)
  refine ⟨⟨p, q, hp, hq, fun k _ => ⟨pc k, qc k⟩⟩, ?_⟩; intro k kn a; constructor
  · rintro ⟨f, ok, rfl⟩
    have low j (jn : j≤n) : L j≤H * C f j := by
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        by_cases z : j=0
        · subst j; simp [ends.1, C]
        · obtain ⟨i, lt, eq⟩ := forward j (by omega) jn; rw [eq]
          have e := ok.2.2 i j lt jn; change _≤H * (C f j - C f i) at e
          nlinarith only [e, ih i lt (by omega)]
    have upper b : ∀ i≤n, n - i=b → H * C f i≤U i := by
      induction b using Nat.strong_induction_on with
      | ind b ih =>
        intro i hi d; rcases lt_or_eq_of_le hi with lt|eq
        · obtain ⟨j, ij, jn, atj⟩ := backward i lt; rw [atj]
          have e := ok.2.2 i j ij jn; change _≤H * (C f j - C f i) at e
          nlinarith only [e, ih (n - j) (by omega) j jn rfl]
        · subst i; rw [ends.2.2.2, show C f n=1 from ok.2.1, mul_one]
    exact ⟨(div_le_iff₀ pos).2 (by linarith only [low k kn]),
      (le_div_iff₀ pos).2 (by linarith only [upper (n - k) k kn rfl])⟩
  · rintro ⟨al, au⟩; by_cases same : L k / H=U k / H
    · exact ⟨p, hp, (pc k).trans (le_antisymm al (au.trans_eq same.symm))⟩
    · let l := L k / H; let u := U k / H
      have gap : 0<u - l := sub_pos.mpr (lt_of_le_of_ne (al.trans au) same)
      let t := (a - l) / (u - l); have nn : 0≤t := div_nonneg (sub_nonneg.mpr al) gap.le
      have one : t≤1 := (div_le_one gap).2 (by linarith only [au])
      have tt : t * (u - l)=a - l := div_mul_cancel₀ _ gap.ne'
      let f := fun i => (1 - t) * p i + t * q i
      have mix j : C f j=(1 - t) * C p j + t * C q j := by
        dsimp [C, f]; rw [sum_add_distrib, mul_sum, mul_sum]
      refine ⟨f,⟨?_, ?_, ?_⟩, ?_⟩
      · intro i h
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr one) (hp.1 i h)) (mul_nonneg nn (hq.1 i h))
      · change C f n=1; rw [mix, show C p n=1 from hp.2.1, show C q n=1 from hq.2.1]; ring
      · intro i j lt jn; have x := hp.2.2 i j lt jn; have y := hq.2.2 i j lt jn
        change _≤H * (C p j - C p i) at x; change _≤H * (C q j - C q i) at y
        change _≤H * (C f j - C f i); rw [mix, mix]
        nlinarith only [mul_le_mul_of_nonneg_left x (sub_nonneg.mpr one),
          mul_le_mul_of_nonneg_left y nn]
      · rw [mix, pc, qc]; change (1 - t) * l + t * u=a; linarith only [tt]

end MathlibExt.GameTheory.LotteryTradeBands
