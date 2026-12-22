/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Inferring an experience-rated premium ladder from filing thresholds -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.NoClaimLadder
open Finset

/-- **Stationary filing indifference and discounted private cost.** Insurance classes run
from $0$ (after a claim) through $N$ (maximum discount). A claim covers the whole loss
and resets next period's class to zero. Not claiming means absorbing the loss and moving
one class up, or staying at $N$. Premium $P_i$ is paid either way. $V_i$ is expected
future cost including today's premium; threshold $t_i$ is the loss making the two
choices equally costly. The finite loss law has probabilities $p_s$ and losses $L_s$.
No particular action is prescribed at a threshold tie.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §6.4.1, p. 130, discounts repeated payoffs.
The no-claim ladder and its indifference equations are defined here. -/
def Fits {S : Type*} [Fintype S] (N : ℕ) (d : ℝ) (p loss : S → ℝ) (t P V : ℕ → ℝ) :=
  ∀ i ≤ N, t i=d * (V 0 - V (min (i + 1) N)) ∧
    V i=P i+∑ s, p s * min (d * V 0) (loss s + d * V (min (i + 1) N))

/-- **Threshold consistency and premium recovery.** With at least two classes, positive
discount $d<1$ and a fixed publicly known loss distribution, the last two thresholds must
coincide because not claiming reaches the same class in either case. This is the only
consistency condition for real premiums. Set $H_0=0$ and $H_{i+1}=t_i/d$. For any
choice $c$ of the class-zero value all class values are $c-H_i$ and all premiums are
$(1-d)c-H_i+t_i-E[\min(L,t_i)]$. Thus prescribing any one premium pins the entire
ladder, and imposing nonnegative premiums puts an explicit floor on $c$. With negative
thresholds indifference refers to the extrapolated loss; the optimal action on actual
losses still follows the same minimum. No claim of identifying an off-support threshold
from observed binary choices alone is made.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §6.4.1, p. 130, concerns continuation values.
The no-claim premium inverse and its common-level ambiguity are proved here. -/
theorem recover {S : Type*} [Fintype S] (p loss : S → ℝ) (mass : ∑ s, p s = 1) (n : ℕ)
    (d : ℝ) (discount : d ∈ Set.Ioo 0 1) (t : ℕ → ℝ) :
    let N := n + 1; let h := fun i => Nat.casesOn (motive := fun _ => ℝ) i 0 (fun j => t j / d)
    let K := fun i => h i - t i+∑ s, p s * min (loss s) (t i)
    let floor := (range (N + 1)).sup' (by simp) K / (1 - d)
    (∀ P V, Fits N d p loss t P V ↔ t n=t N ∧ ∀ i ≤ N,
      V i=V 0 - h i ∧ P i=(1 - d) * V 0 - K i) ∧
      (∀ c, (∃ P V, Fits N d p loss t P V ∧ V 0=c ∧ ∀ i ≤ N, 0 ≤ P i) ↔ t n=t N ∧ floor ≤ c) ∧
      ∀ P V P' V' j, j ≤ N → Fits N d p loss t P V → Fits N d p loss t P' V' → P j=P' j →
        ∀ i ≤ N, P i=P' i ∧ V i=V' i := by
  classical
  intro N h K floor
  have law P V : Fits N d p loss t P V ↔ t n=t N ∧ ∀ i ≤ N,
      V i=V 0 - h i ∧ P i=(1 - d) * V 0 - K i := by
    have price i (nxt : t i=d * (V 0 - V (min (i + 1) N))) :
        (∑ s, p s * min (d * V 0) (loss s + d * V (min (i + 1) N)))=
          d * V 0 - t i+∑ s, p s * min (loss s) (t i) := by
      have e s : min (d * V 0) (loss s + d * V (min (i + 1) N))=
          min (loss s) (t i) + (d * V 0 - t i) := by
        rw [← min_add_add_right]; rw [min_comm]; congr 1 <;> linarith only [nxt]
      simp_rw [e, mul_add]; rw [sum_add_distrib,← sum_mul, mass, one_mul]; ring
    constructor
    · intro ok
      have first := (ok n (by dsimp [N]; omega)).1; have last := (ok N le_rfl).1
      have cut : t n=t N := by dsimp [N] at *; simp at first last; linarith only [first, last]
      refine ⟨cut, ?_⟩; intro i bound
      have vi : V i=V 0 - h i := by
        cases i with
        | zero => dsimp [h]; ring
        | succ j =>
          have v := (ok j (by omega)).1; rw [min_eq_left bound] at v
          dsimp [h]; field_simp [discount.1.ne']; linarith only [v]
      have e := (ok i bound).2; rw [price i (ok i bound).1] at e
      exact ⟨vi, by dsimp [K]; linarith only [e, vi]⟩
    · rintro ⟨endT, all⟩ i bound
      have step : t i=d * (V 0 - V (min (i + 1) N)) := by
        rcases lt_or_eq_of_le bound with less|rfl
        · rw [min_eq_left (by omega), (all (i + 1) (by omega)).1]
          dsimp [h]; rw [sub_sub_cancel]; field_simp [discount.1.ne']
        · rw [min_eq_right (by omega), (all N le_rfl).1,← endT]
          dsimp [h, N]; rw [sub_sub_cancel]; field_simp [discount.1.ne']
      refine ⟨step, ?_⟩; rw [price i step]; have v := all i bound; dsimp [K] at v
      linarith only [v.1, v.2]
  have band c : floor ≤ c ↔ ∀ i ≤ N, K i ≤ (1 - d) * c := by
    dsimp [floor]; rw [div_le_iff₀ (sub_pos.mpr discount.2), sup'_le_iff]; simp [mul_comm c]
  refine ⟨law, ?_, ?_⟩
  · intro c; constructor
    · rintro ⟨P, V, ok, level, nn⟩; obtain ⟨tie, all⟩ := (law P V).1 ok
      refine ⟨tie, (band c).2 (fun i hi => ?_)⟩; have z := (all i hi).2
      rw [level] at z; linarith [nn i hi]
    · rintro ⟨tie, bud⟩; let P := fun i => (1 - d) * c - K i; let V := fun i => c - h i
      have lvl : V 0=c := by dsimp [V, h]; ring
      refine ⟨P, V, (law P V).2 ⟨tie, fun i _ => by rw [lvl]; exact ⟨rfl, rfl⟩⟩, lvl, ?_⟩
      intro i hi; exact sub_nonneg.mpr ((band c).1 bud i hi)
  · intro P V P' V' j jn one two same i hi
    have a := ((law P V).1 one).2; have b := ((law P' V').1 two).2
    have e : (1 - d) * (V 0 - V' 0)=0 := by linarith only [(a j jn).2, (b j jn).2, same]
    have base := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_pos.mpr discount.2).ne')
    rw [(a i hi).1, (a i hi).2, (b i hi).1, (b i hi).2, base]; exact ⟨rfl, rfl⟩

end MathlibExt.GameTheory.NoClaimLadder
