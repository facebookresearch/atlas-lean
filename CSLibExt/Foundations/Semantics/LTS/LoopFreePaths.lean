/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.InductiveInvariant
public import CSLibExt.Foundations.Semantics.LTS.OmegaRun

/-!
# Loop-free paths of a transition system

A finite run is loop-free when none of its visited states repeats. Contiguous subpaths of
loop-free runs are loop-free, and a run of least length among all runs with the same endpoints
is loop-free. Safety of a state property means it holds on every state reachable from the
initial set. Neither the state space nor the label type needs to be finite. The unlabelled
transition relation can be arbitrary: use `Unit` labels and set `Tr s () t` to the desired
relation between `s` and `t`.

## References

* Mary Sheeran, Satnam Singh, and Gunnar Stålmarck, *Checking Safety Properties Using Induction
  and a SAT-Solver*, Formal Methods in Computer-Aided Design (FMCAD 2000), LNCS 1954,
  Springer, 2000, printed pp. 108–125 (pp. 127–144 in the DOI metadata), §2 for safety and
  §2.1 for loop-free paths. https://doi.org/10.1007/3-540-40922-X_8
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.LTS

variable {State Label : Type*} {lts : LTS State Label}

/-- **Loop-free path.** A state sequence is a loop-free path of length $n$ if each consecutive
pair through index $n$ is joined by a transition with some label, and the $n+1$ states at
indices $0$ through $n$ are pairwise distinct. A length-zero path visits only its first state;
states after index $n$ are unconstrained.

Source: Sheeran, Singh, and Stålmarck, *Checking Safety Properties Using Induction and a
SAT-Solver*, §2.1. -/
def LoopFreePath (lts : LTS State Label) (ss : ℕ → State) (n : ℕ) : Prop :=
  lts.FiniteRun ss n ∧ Function.Injective (fun i : Fin (n + 1) => ss i)

/-- **Loop-free paths are finite runs.** A loop-free path of length $n$ has a labelled
transition at each of its $n$ steps. -/
theorem LoopFreePath.finiteRun {ss : ℕ → State} {n : ℕ} (h : lts.LoopFreePath ss n) :
    lts.FiniteRun ss n :=
  h.1

/-- **Loop-free paths by index comparisons.** A sequence is a loop-free path of length $n$
exactly when each pair at consecutive indices $i,i+1$ with $i<n$ is an unlabelled transition,
and the states at indices $i<j\le n$ differ. -/
theorem loopFreePath_iff {ss : ℕ → State} {n : ℕ} :
    lts.LoopFreePath ss n ↔
      (∀ i < n, lts.UnlabelledTr (ss i) (ss (i + 1))) ∧
        (∀ i j, i < j → j ≤ n → ss i ≠ ss j) := by
  constructor
  · rintro ⟨hsteps, hinj⟩
    refine ⟨hsteps, fun i j hij hjn heq => ?_⟩
    have h : (⟨i, by omega⟩ : Fin (n + 1)) = ⟨j, by omega⟩ := hinj heq
    exact (Nat.ne_of_lt hij) (congrArg Fin.val h)
  · rintro ⟨hsteps, hne⟩
    refine ⟨hsteps, fun i j heq => Fin.ext ?_⟩
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (hne i j h (by omega) heq).elim
    · exact h
    · exact (hne j i h (by omega) heq.symm).elim

/-- **Subpaths of loop-free paths.** If a path of length $n$ is loop-free, its contiguous
subpath starting at index $j$ and of length $k$ is loop-free whenever $j+k\le n$.

Source: Sheeran, Singh, and Stålmarck, *Checking Safety Properties Using Induction and a
SAT-Solver*, §2.1. -/
theorem LoopFreePath.subpath {ss : ℕ → State} {n : ℕ} (h : lts.LoopFreePath ss n)
    {j k : ℕ} (hjk : j + k ≤ n) : lts.LoopFreePath (fun i => ss (i + j)) k := by
  have hrun : lts.FiniteRun (Semantics.shiftSeq ss j) k :=
    finiteRun_shift (finiteRun_mono h.finiteRun hjk)
  exact loopFreePath_iff.mpr ⟨hrun, fun a b hab hbk =>
    (loopFreePath_iff.mp h).2 (a + j) (b + j) (by omega) (by omega)⟩

private theorem exists_shorter_finiteRun {ss : ℕ → State} {n i j : ℕ}
    (hrun : lts.FiniteRun ss n) (hij : i < j) (hjn : j ≤ n) (heq : ss i = ss j) :
    ∃ (tt : ℕ → State) (m : ℕ), m < n ∧ lts.FiniteRun tt m ∧ tt 0 = ss 0 ∧ tt m = ss n := by
  let tt (k : ℕ) := if k < i then ss k else ss (k + (j - i))
  have hsuffix {k : ℕ} (hk : i ≤ k) : tt k = ss (k + (j - i)) :=
    ite_eq_right (Nat.not_lt.mpr hk)
  have hprefix {k : ℕ} (hk : k ≤ i) : tt k = ss k := by
    rcases lt_or_eq_of_le hk with hk | rfl
    · exact ite_eq_left hk
    · rw [hsuffix le_rfl, show k + (j - k) = j by omega, heq]
  refine ⟨tt, n - (j - i), by omega, ?_, hprefix (Nat.zero_le i), ?_⟩
  · intro k hk
    by_cases hki : k < i
    · rw [hprefix hki.le, hprefix (by omega : k + 1 ≤ i)]
      exact hrun k (by omega)
    · rw [hsuffix (by omega : i ≤ k), hsuffix (by omega : i ≤ k + 1),
        show k + 1 + (j - i) = k + (j - i) + 1 by omega]
      exact hrun (k + (j - i)) (by omega)
  · rw [hsuffix (by omega : i ≤ n - (j - i)), show n - (j - i) + (j - i) = n by omega]

/-- **Shortest paths are loop-free.** A finite run of length $n$ is loop-free if every finite
run from its first state to its last state has length at least $n$. Competing runs need not
have the same labels, and length zero is allowed.

Source: Sheeran, Singh, and Stålmarck, *Checking Safety Properties Using Induction and a
SAT-Solver*, §2.1. -/
theorem shortest_loopFreePath {ss : ℕ → State} {n : ℕ} (hrun : lts.FiniteRun ss n)
    (hmin : ∀ (tt : ℕ → State) (m : ℕ), lts.FiniteRun tt m →
      tt 0 = ss 0 → tt m = ss n → n ≤ m) : lts.LoopFreePath ss n := by
  refine loopFreePath_iff.mpr ⟨hrun, fun i j hij hjn heq => ?_⟩
  obtain ⟨tt, m, hlt, ht, hstart, hend⟩ := exists_shorter_finiteRun hrun hij hjn heq
  exact (Nat.not_le_of_lt hlt) (hmin tt m ht hstart hend)

/-- **Safety of a state property.** A transition system is $P$-safe from the initial set $I$
if every state reachable from $I$ by a finite trace is in $P$. The empty trace counts, so in
particular all initial states must be in $P$.

Source: Sheeran, Singh, and Stålmarck, *Checking Safety Properties Using Induction and a
SAT-Solver*, §2. -/
def IsPSafe (lts : LTS State Label) (initial P : Set State) : Prop :=
  lts.reachableFrom initial ⊆ P

/-- **Safety by finite-run endpoints.** A system is $P$-safe from $I$ exactly when the endpoint
of every finite run starting in $I$ is in $P$, including runs of length zero. -/
theorem isPSafe_iff_forall_finiteRun {initial P : Set State} :
    lts.IsPSafe initial P ↔
      ∀ (ss : ℕ → State) (n : ℕ), ss 0 ∈ initial → lts.FiniteRun ss n → ss n ∈ P := by
  constructor
  · intro h ss n hstart hrun
    exact h ⟨ss 0, hstart, finiteRun_canReach hrun⟩
  · intro h t ht
    obtain ⟨s, hstart, hreach⟩ := ht
    obtain ⟨ss, n, hs, ht, hrun⟩ := exists_finiteRun_of_canReach hreach
    rw [← ht]
    exact h ss n (hs.symm ▸ hstart) hrun

end Cslib.LTS
