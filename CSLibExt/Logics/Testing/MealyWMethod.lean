/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Testing.MealyConformance
import Mathlib.Data.Fintype.Card

/-!
# Bounded-state completeness of the W-method for Mealy machines

For a minimal finite-state Mealy specification with $n$ states, let $P$ be a finite state
cover and $W$ a finite characterization set, both containing the empty word. If $m \ge n$,
agreement on whole output words for $P \cdot I^{\le m-n+1} \cdot W$ implies conformance for
every Mealy implementation over the same alphabets with at most $m$ states in total,
including unreachable states. The proof counts only the implementation states reached by
the access words and their extensions, not the test words themselves. Neither alphabet needs
to be finite, so the suite need not be finite either.

## References

* Bálint Kocsis and Jurriaan Rot, *Complete Test Suites for Automata in Monoidal Closed
  Categories*, FoSSaCS 2025, LNCS 15691, pp. 198–219, Definitions 2.2–2.4, Lemmas 2.5–2.6,
  Corollary 2.7 and §5.1. https://doi.org/10.1007/978-3-031-90897-2_10
* Loes Kruger, Sebastian Junges and Jurriaan Rot, *Small Test Suites for Active Automata
  Learning*, TACAS 2024, LNCS 14571, pp. 109–129, Lemma 3.8 (the Mealy-machine argument).
* T. S. Chow, *Testing Software Design Modeled by Finite-State Machines*, IEEE Transactions
  on Software Engineering SE-4(3), pp. 178–187 (1978).
* M. P. Vasilevskii, *Failure diagnosis of automata*, Cybernetics 9(4), pp. 653–665 (1973).
-/

public section

set_option autoImplicit false

namespace Cslib.Automata.MealyMachine

variable {S T I O : Type*}

private theorem runState_append_aux (M : MealyMachine S I O) (q : S) (u v : List I) :
    M.runState q (u ++ v) = M.runState (M.runState q u) v := by
  rw [← M.seq_runState_eq (u ++ v), SequentialTransducer.runState_append,
    M.seq_runState_eq, M.seq_runState_eq]

private theorem runOut_append_aux (M : MealyMachine S I O) (q : S) (u v : List I) :
    M.runOut q (u ++ v) = M.runOut q u ++ M.runOut (M.runState q u) v := by
  rw [← M.seq_runOut_eq (u ++ v), SequentialTransducer.runOut_append,
    M.seq_runOut_eq, M.seq_runState_eq, M.seq_runOut_eq]

-- A layer contains the states reached by access words followed by at most `j` letters.
-- Filtering the state space works even when there are infinitely many such words.
private theorem bounded_representatives [Fintype T] [DecidableEq T] (impl : MealyMachine T I O)
    (P : Finset (List I)) (n m : ℕ) (hnm : n ≤ m) (hm : Fintype.card T ≤ m)
    (hn : n ≤ (P.image (impl.runState impl.start)).card) {p u : List I}
    (hp : p ∈ P) (hu : u.length ≤ m - n + 1) :
    ∃ p' ∈ P, ∃ u' : List I, u'.length ≤ m - n ∧
      impl.runState impl.start (p' ++ u') = impl.runState impl.start (p ++ u) := by
  classical
  let k := m - n
  let layer (j : ℕ) : Finset T := Finset.univ.filter fun q =>
    ∃ p ∈ P, ∃ u : List I, u.length ≤ j ∧ impl.runState impl.start (p ++ u) = q
  have mem_layer {j : ℕ} {q : T} : q ∈ layer j ↔
      ∃ p ∈ P, ∃ u : List I, u.length ≤ j ∧ impl.runState impl.start (p ++ u) = q := by
    simp [layer]
  have hmono {i j : ℕ} (h : i ≤ j) : layer i ⊆ layer j := by
    intro q hq
    obtain ⟨v, hv, w, hw, rfl⟩ := mem_layer.mp hq
    exact mem_layer.mpr ⟨v, hv, w, hw.trans h, rfl⟩
  have hbase : P.image (impl.runState impl.start) ⊆ layer 0 := by
    intro q hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    exact mem_layer.mpr ⟨v, hv, [], Nat.le_refl 0, by rw [List.append_nil]⟩
  -- Once two consecutive layers agree, the earlier layer is closed under all runs.
  have hclosed {j : ℕ} (h : layer (j + 1) ⊆ layer j) {q : T} (hq : q ∈ layer j)
      (xs : List I) : impl.runState q xs ∈ layer j := by
    induction xs generalizing q with
    | nil => exact hq
    | cons a xs ih =>
      rw [runState_cons]
      apply ih
      obtain ⟨v, hv, w, hw, rfl⟩ := mem_layer.mp hq
      apply h
      refine mem_layer.mpr ⟨v, hv, w ++ [a], ?_, ?_⟩
      · simpa only [List.length_append, List.length_singleton] using Nat.succ_le_succ hw
      · rw [← List.append_assoc, runState_append_aux, runState_cons]
        rfl
  have hstable : layer (k + 1) ⊆ layer k := by
    by_contra hnot
    have hgrow (j : ℕ) (hj : j ≤ k) : (layer j).card < (layer (j + 1)).card := by
      apply Finset.card_lt_card
      refine ssubset_iff_subset_not_subset.mpr ⟨hmono (Nat.le_succ j), ?_⟩
      intro h
      apply hnot
      intro q hq
      obtain ⟨v, hv, w, _, rfl⟩ := mem_layer.mp hq
      rw [runState_append_aux]
      exact hmono hj (hclosed h (hmono (Nat.zero_le j)
        (hbase (Finset.mem_image_of_mem _ hv))) w)
    have hcount (j : ℕ) (hj : j ≤ k + 1) : n + j ≤ (layer j).card := by
      induction j with
      | zero => simpa only [Nat.add_zero] using hn.trans (Finset.card_le_card hbase)
      | succ j ih =>
        exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (hgrow j (by omega)))
    have hlarge := hcount (k + 1) (le_refl _)
    have hsmall := (layer (k + 1)).card_le_univ
    omega
  exact mem_layer.mp (hstable (mem_layer.mpr ⟨p, hp, u, hu, rfl⟩))

/-- **The W-method gives complete test suites.** Let `spec` be a deterministic, completely
specified Mealy machine with $n$ states, minimal in the sense that states with equal output
words on every input word are equal. Let $P$ be a finite state cover containing the empty
word and reaching every specification state from the start, and let $W$ be a finite
characterization set containing the empty word: equality of output words on $W$ implies
state equivalence. For $m \ge n$, any implementation with a finite state space of size at
most $m$ that agrees with `spec` on each $puw$ with $p \in P$, $|u| \le m-n+1$, and $w \in W$
conforms to `spec`. Both agreement and conformance compare whole output words from the start
states. The two machines share their alphabets; neither alphabet is required to be finite.

This is the whole-output-word Mealy version of Kocsis and Rot, *Complete Test Suites for
Automata in Monoidal Closed Categories*, Definitions 2.2–2.4, Lemmas 2.5–2.6, Corollary 2.7
and §5.1. -/
theorem conforms_of_passes_w_method [Fintype S] (spec : MealyMachine S I O)
    (P W : Finset (List I)) {m : ℕ} (hm : Fintype.card S ≤ m)
    (hmin : ∀ q q', (∀ w, spec.runOut q w = spec.runOut q' w) → q = q')
    (hP : [] ∈ P ∧ ∀ q, ∃ p ∈ P, spec.runState spec.start p = q)
    (hW : [] ∈ W ∧ ∀ q q', (∀ w ∈ W, spec.runOut q w = spec.runOut q' w) →
      ∀ w, spec.runOut q w = spec.runOut q' w)
    (impl : MealyMachine T I O) (hdom : impl.InFaultDomain m)
    (hpass : ∀ p ∈ P, ∀ u : List I, u.length ≤ m - Fintype.card S + 1 → ∀ w ∈ W,
      impl.runOut impl.start (p ++ u ++ w) = spec.runOut spec.start (p ++ u ++ w)) :
    impl.Conforms spec := by
  classical
  let k := m - Fintype.card S
  have : Finite T := hdom.1
  let _ := Fintype.ofFinite T
  have hmT : Fintype.card T ≤ m := by simpa only [Nat.card_eq_fintype_card] using hdom.2
  -- Cancel the output already produced on the prefix to compare the suffix outputs.
  have hsuffix {p u v : List I} (hp : p ∈ P) (hu : u.length ≤ k + 1)
      (hv : impl.runOut impl.start (p ++ u ++ v) = spec.runOut spec.start (p ++ u ++ v)) :
      impl.runOut (impl.runState impl.start (p ++ u)) v =
        spec.runOut (spec.runState spec.start (p ++ u)) v := by
    have hpre := hpass p hp u hu [] hW.1
    rw [List.append_nil] at hpre
    rw [runOut_append_aux impl impl.start (p ++ u) v,
      runOut_append_aux spec spec.start (p ++ u) v, hpre] at hv
    exact List.append_cancel_left hv
  -- If tested prefixes reach the same implementation state, the reference states coincide.
  have hsame {p u p' u' : List I} (hp : p ∈ P) (hp' : p' ∈ P) (hu : u.length ≤ k + 1)
      (hu' : u'.length ≤ k + 1)
      (he : impl.runState impl.start (p ++ u) = impl.runState impl.start (p' ++ u')) :
      spec.runState spec.start (p ++ u) = spec.runState spec.start (p' ++ u') := by
    apply hmin _ _ (hW.2 _ _ ?_)
    intro w hw
    have h := hsuffix hp hu (hpass p hp u hu w hw)
    rw [he] at h
    exact h.symm.trans (hsuffix hp' hu' (hpass p' hp' u' hu' w hw))
  -- Chosen access words for different specification states reach different impl states.
  have hn : Fintype.card S ≤ (P.image (impl.runState impl.start)).card := by
    choose access haccess hstate using hP.2
    let f (q : S) : ↥(P.image (impl.runState impl.start)) :=
      ⟨impl.runState impl.start (access q), Finset.mem_image_of_mem _ (haccess q)⟩
    rw [← Fintype.card_coe]
    apply Fintype.card_le_of_injective f
    intro q q' h
    have he := congrArg Subtype.val h
    have hnil : ([] : List I).length ≤ k + 1 := Nat.zero_le _
    simpa only [List.append_nil, hstate] using
      hsame (haccess q) (haccess q') hnil hnil (by simpa only [List.append_nil] using he)
  -- Relate states reached by the same prefix at the stable layer.
  let R (t : T) (s : S) : Prop :=
    ∃ p ∈ P, ∃ u : List I, u.length ≤ k ∧
      impl.runState impl.start (p ++ u) = t ∧ spec.runState spec.start (p ++ u) = s
  have hstep {t : T} {s : S} (h : R t s) (a : I) :
      (impl.step t a).2 = (spec.step s a).2 ∧ R (impl.step t a).1 (spec.step s a).1 := by
    obtain ⟨p, hp, u, hu, ht, hs⟩ := h
    have hlen : (u ++ [a]).length ≤ k + 1 := by
      simpa only [List.length_append, List.length_singleton] using Nat.succ_le_succ hu
    have htest := hpass p hp (u ++ [a]) hlen [] hW.1
    rw [List.append_nil, ← List.append_assoc] at htest
    have hout := hsuffix hp (hu.trans (Nat.le_succ k)) htest
    rw [ht, hs, runOut_cons, runOut_cons] at hout
    refine ⟨(List.cons.inj hout).1, ?_⟩
    obtain ⟨p', hp', u', hu', hrep⟩ := bounded_representatives impl P _ m hm hmT hn hp hlen
    have hstates := hsame hp' hp (hu'.trans (Nat.le_succ k)) hlen hrep
    rw [← List.append_assoc, runState_append_aux impl impl.start (p ++ u) [a],
      ht, runState_cons] at hrep
    rw [← List.append_assoc, runState_append_aux spec spec.start (p ++ u) [a],
      hs, runState_cons] at hstates
    exact ⟨p', hp', u', hu', hrep, hstates⟩
  have hrun (xs : List I) {t : T} {s : S} (h : R t s) :
      impl.runOut t xs = spec.runOut s xs := by
    induction xs generalizing t s with
    | nil => rfl
    | cons a xs ih =>
      obtain ⟨hout, hnext⟩ := hstep h a
      rw [runOut_cons, runOut_cons, hout, ih hnext]
  intro xs
  exact hrun xs ⟨[], hP.1, [], Nat.zero_le k, rfl, rfl⟩

end Cslib.Automata.MealyMachine
