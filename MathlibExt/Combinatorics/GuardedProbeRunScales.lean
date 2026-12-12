/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Recovering weighted probe runs from guard insertions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary lookup, pp. 66–67. Vadhan discusses static bucket lookup. The
stopping-guard interventions and reconstruction of start and residual cost profiles are derived
here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.GuardedProbeRunScales

/-- **Saving from a sequence of guards inserted before a fixed terminating slot.**
Positions are in increasing scan order. Between consecutive guards, the increase in
cumulative start mass is newly intercepted, saving the remaining travel cost of the later
guard. The first call uses zero previous mass. This formula need not assume uniform
starting addresses or constant travel cost.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary lookup, pp. 66–67. Vadhan uses hash buckets for static lookup. This
weighted stopping-guard run is defined here. -/
def saved {I : Type*} (P D : I → ℝ) : ℝ → List I → ℝ
  | _,[] => 0
  | last,i::L => (P i-last)*D i+saved P D (P i) L

/-- **Singleton guards and neighboring guard pairs calibrate every placement up to one scale.**
For a nonempty run indexed from zero through $n$, let both candidates have strictly
positive cumulative starting masses and residual costs at those positions. Match all
singleton savings and the double savings on every adjacent ordered pair. This is
equivalent to multiplying every mass by one positive constant and dividing all costs
by that constant. Every increasing choice of guards then gives the same saving. The
identity even holds for arbitrary lists drawn from the run, and fixing any positive
mass pins the scale.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary lookup, pp. 66–67. Vadhan discusses static dictionary probes.
Reconstruction of cumulative start and travel profiles from controlled guard placements is proved
here. -/
theorem scales (n : ℕ) (P D Q E : ℕ → ℝ) (pos : ∀ i ≤ n, 0 < P i ∧ 0 < D i ∧ 0 < Q i ∧ 0 < E i) :
    let obs := fun L ↦ saved P D 0 L=saved Q E 0 L
    let near := (∀ i≤n,obs [i]) ∧ ∀ i<n,obs [i,i+1]
    (near ↔ ∃ c : ℝ,0 < c ∧ ∀ i≤n,Q i=c*P i ∧ c*E i=D i) ∧
      (near ↔ ∀ L,(∀ i∈L,i≤n) → obs L) := by
  intro obs near
  have forward (h : near) : ∃ c : ℝ,0 < c ∧ ∀ i≤n,Q i=c*P i ∧ c*E i=D i := by
    have single i (hn : i≤n) : P i*D i=Q i*E i := by simpa [obs,saved] using h.1 i hn
    let c := Q 0/P 0; have cp : 0<c := div_pos (pos 0 (by omega)).2.2.1 (pos 0 (by omega)).1
    have mass i (hn : i≤n) : Q i=c*P i := by
      induction i with
      | zero => exact (div_mul_cancel₀ _ (pos 0 hn).1.ne').symm
      | succ i ih =>
        have lt : i<n := by omega
        have a := h.2 i lt; dsimp [obs,saved] at a; have anchor := ih (by omega)
        have cross : P i*D (i+1)=Q i*E (i+1) := by
          linear_combination single i (by omega)+single (i+1) hn-a
        have rate : D (i+1)=c*E (i+1) := by
          apply mul_left_cancel₀ (pos i (by omega)).1.ne'
          rw [anchor] at cross; linear_combination cross
        apply mul_right_cancel₀ (pos (i+1) hn).2.2.2.ne'; have s := single (i+1) hn
        rw [rate] at s; linear_combination -s
    refine ⟨c,cp,fun i hn ↦ ⟨mass i hn,?_⟩⟩; have s := single i hn; rw [mass i hn] at s
    apply mul_right_cancel₀ (pos i hn).1.ne'; linear_combination -s
  have full (h : ∃ c : ℝ,0 < c ∧ ∀ i≤n,Q i=c*P i ∧ c*E i=D i) L (ok : ∀ i∈L,i≤n) : obs L := by
    obtain ⟨c,_,f⟩ := h
    have prop (K : List ℕ) (fit : ∀ i∈K,i≤n) (x : ℝ) : saved P D x K=saved Q E (c*x) K := by
      induction K generalizing x with
      | nil => rfl
      | cons i K ih =>
        obtain ⟨q,e⟩ := f i (fit _ (List.mem_cons_self ..))
        have step := ih (fun j hj ↦ fit j (List.mem_cons_of_mem _ hj)) (P i)
        simp only [saved,q,← e]; rw [step]; ring
    simpa [obs] using prop L ok 0
  have extract (h : ∀ L,(∀ i∈L,i≤n) → obs L) : near :=
    ⟨fun i hi ↦ h _ (by simpa using hi),fun i hi ↦ h _ (by simp; omega)⟩
  exact ⟨⟨forward,fun h ↦ extract (full h)⟩,⟨fun h ↦ full (forward h),extract⟩⟩

end MathlibExt.Combinatorics.GuardedProbeRunScales
