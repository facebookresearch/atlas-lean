/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.EffectiveSynthesisPool

/-!
# Deciding reachability in atom transition systems by a finite exploration

Combining the pool lemma of `EffectiveSynthesisPool` with a saturation over a finite universe
gives a terminating, complete procedure for the reachability of an equivariant acceptance
condition in an atom transition system: explore, from the initial configurations, all steps on
letters whose atoms lie in a pool `P` with more than `k` atoms, for as many rounds as there are
configurations with atoms in `P`.

## Main definitions

* `Cslib.Automata.Register.EffectiveSynthesis.explore`: rounds of breadth-first saturation of a
  finite set under a successor function `X → Finset X`.
* `EffectiveTS`: an atom transition system together with computable successors and a computable
  finite universe of configurations with atoms in a given finite set.
* `EffectiveTS.reachPool`: the configurations reached from given initial configurations along
  words with atoms in `P`.

## Main results

* `mem_explore_card_iff`: inside a finite universe closed under successors, `U.card` rounds of
  exploration compute exactly the reflexive-transitive successor closure of the initial set.
* `EffectiveTS.exists_accepting_run_iff`: an equivariant acceptance condition is reachable from
  an initial configuration with atoms in `P` iff `reachPool` contains an accepting
  configuration; this is a decision procedure since `reachPool` is computed by `explore`.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Section 9.
-/

@[expose] public section

namespace Cslib.Automata.Register.EffectiveSynthesis

section Explore

variable {X : Type*} [DecidableEq X]

/-- `n` rounds of breadth-first saturation of `init` under the successor function `succ`. -/
def explore (succ : X → Finset X) (init : Finset X) : ℕ → Finset X
  | 0 => init
  | n + 1 => explore succ init n ∪ (explore succ init n).biUnion succ

variable (succ : X → Finset X) (init : Finset X)

theorem explore_succ (n : ℕ) :
    explore succ init (n + 1) = explore succ init n ∪ (explore succ init n).biUnion succ := rfl

theorem explore_subset_succ (n : ℕ) : explore succ init n ⊆ explore succ init (n + 1) :=
  Finset.subset_union_left

theorem explore_mono {m n : ℕ} (h : m ≤ n) : explore succ init m ⊆ explore succ init n := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (explore_subset_succ succ init _)

theorem init_subset_explore (n : ℕ) : init ⊆ explore succ init n :=
  explore_mono succ init (Nat.zero_le n)

/-- Every explored element is reachable from the initial set. -/
theorem reach_of_mem_explore {n : ℕ} {x : X} (hx : x ∈ explore succ init n) :
    ∃ x₀ ∈ init, Relation.ReflTransGen (fun a b => b ∈ succ a) x₀ x := by
  induction n generalizing x with
  | zero => exact ⟨x, hx, .refl⟩
  | succ n ih =>
    rcases Finset.mem_union.mp hx with hx | hx
    · exact ih hx
    · obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨x₀, hx₀, hr⟩ := ih hy
      exact ⟨x₀, hx₀, hr.tail hxy⟩

/-- Exploration stays in any finite universe that contains the initial set and is closed under
successors. -/
theorem explore_subset_univ {U : Finset X} (hinit : init ⊆ U) (hU : ∀ x ∈ U, succ x ⊆ U)
    (n : ℕ) : explore succ init n ⊆ U := by
  induction n with
  | zero => exact hinit
  | succ n ih =>
    refine Finset.union_subset ih ?_
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.mp hx
    exact hU y (ih hy) hxy

/-- Once a round adds nothing, exploration is stable from then on. -/
theorem explore_eq_of_stable {n : ℕ} (h : explore succ init (n + 1) = explore succ init n)
    {m : ℕ} (hm : n ≤ m) : explore succ init m = explore succ init n := by
  induction hm with
  | refl => rfl
  | step _ ih => rw [explore_succ, ih, ← explore_succ, h]

/-- Inside a finite universe, some round at most `U.card` adds nothing. -/
theorem exists_stable_le_card {U : Finset X} (hinit : init ⊆ U) (hU : ∀ x ∈ U, succ x ⊆ U) :
    ∃ n ≤ U.card, explore succ init (n + 1) = explore succ init n := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hgrow : ∀ n ≤ U.card + 1, n ≤ (explore succ init n).card := by
    intro n hn
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hne := hcon n (by omega)
      have hss : explore succ init n ⊂ explore succ init (n + 1) :=
        (explore_subset_succ succ init n).ssubset_of_ne (Ne.symm hne)
      exact (Nat.succ_le_succ (ih (by omega))).trans (Finset.card_lt_card hss)
  have h1 := hgrow (U.card + 1) le_rfl
  have h2 := Finset.card_le_card (explore_subset_univ succ init hinit hU (U.card + 1))
  omega

/-- Inside a finite universe `U` closed under successors, `U.card` rounds of exploration compute
exactly the reflexive-transitive successor closure of the initial set. -/
theorem mem_explore_card_iff {U : Finset X} (hinit : init ⊆ U) (hU : ∀ x ∈ U, succ x ⊆ U)
    {x : X} :
    x ∈ explore succ init U.card ↔
      ∃ x₀ ∈ init, Relation.ReflTransGen (fun a b => b ∈ succ a) x₀ x := by
  refine ⟨reach_of_mem_explore succ init, ?_⟩
  obtain ⟨n, hn, hstab⟩ := exists_stable_le_card succ init hinit hU
  rw [explore_eq_of_stable succ init hstab hn]
  rintro ⟨x₀, hx₀, hr⟩
  induction hr with
  | refl => exact init_subset_explore succ init n hx₀
  | tail _ hbc ih =>
    have hclosed : (explore succ init n).biUnion succ ⊆ explore succ init n := by
      intro y hy
      have : y ∈ explore succ init (n + 1) := Finset.mem_union_right _ hy
      rwa [hstab] at this
    exact hclosed (Finset.mem_biUnion.mpr ⟨_, ih, hbc⟩)

end Explore

/-! ### Effective atom transition systems -/

/-- An atom transition system with computable successors on each letter and a computable finite
universe of all configurations whose atoms lie in a given finite set. -/
structure EffectiveTS (Atom S X : Type*) [DecidableEq Atom] [MulAction (Equiv.Perm Atom) X]
    extends AtomTS Atom S X where
  /-- The finite set of successors of a configuration on a letter. -/
  succ : X → S × Atom → Finset X
  /-- Successors are exactly the targets of steps. -/
  mem_succ : ∀ x p y, y ∈ succ x p ↔ step x p y
  /-- The configurations whose atoms lie in a finite set of atoms. -/
  univ : Finset Atom → Finset X
  /-- Membership in `univ P` means having atoms in `P`. -/
  mem_univ : ∀ P x, x ∈ univ P ↔ atoms x ⊆ P

namespace EffectiveTS

variable {Atom S X : Type*} [DecidableEq Atom] [MulAction (Equiv.Perm Atom) X] [DecidableEq X]
variable [Fintype S]

/-- Successors of a configuration on all letters with atoms in `P`. -/
def poolSucc (E : EffectiveTS Atom S X) (P : Finset Atom) (x : X) : Finset X :=
  ((Finset.univ : Finset S) ×ˢ P).biUnion (E.succ x)

/-- Run `(E.univ P).card` rounds of pool-restricted exploration from `init`; when every state in
`init` has its atoms in `P`, this equals the set of states reachable from `init` along words with
atoms in `P` (see `mem_reachPool_iff`). -/
def reachPool (E : EffectiveTS Atom S X) (P : Finset Atom) (init : Finset X) : Finset X :=
  explore (E.poolSucc P) init (E.univ P).card

theorem mem_poolSucc (E : EffectiveTS Atom S X) {P : Finset Atom} {x y : X} :
    y ∈ E.poolSucc P x ↔ ∃ p : S × Atom, p.2 ∈ P ∧ E.step x p y := by
  simp only [poolSucc, Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, true_and,
    E.mem_succ]

theorem poolSucc_subset_univ (E : EffectiveTS Atom S X) {P : Finset Atom} {x : X}
    (hx : x ∈ E.univ P) : E.poolSucc P x ⊆ E.univ P := by
  intro y hy
  obtain ⟨p, hp, hs⟩ := E.mem_poolSucc.mp hy
  rw [E.mem_univ] at hx ⊢
  exact (E.atoms_step hs).trans (Finset.insert_subset hp hx)

theorem reflTransGen_poolSucc_iff (E : EffectiveTS Atom S X) {P : Finset Atom} {x y : X} :
    Relation.ReflTransGen (fun a b => b ∈ E.poolSucc P a) x y ↔
      ∃ w : List (S × Atom), (∀ p ∈ w, p.2 ∈ P) ∧ E.Run x w y := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], by simp, .nil _⟩
    | head hab _ ih =>
      obtain ⟨p, hp, hs⟩ := E.mem_poolSucc.mp hab
      obtain ⟨w, hw, hr⟩ := ih
      refine ⟨p :: w, ?_, .cons hs hr⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hp
      · exact hw q hq
  · rintro ⟨w, hw, hr⟩
    induction hr with
    | nil => exact .refl
    | @cons a b c p w hs _ ih =>
      refine Relation.ReflTransGen.head (E.mem_poolSucc.mpr ⟨p, hw p (by simp), hs⟩) ?_
      exact ih fun q hq => hw q (by simp [hq])

/-- Exactness of `reachPool`: when every state in `init` has its atoms in `P`, `E.reachPool P init`
is the exact set of states reachable from `init` along words with atoms in `P`. -/
theorem mem_reachPool_iff (E : EffectiveTS Atom S X) {P : Finset Atom} {init : Finset X}
    (hinit : ∀ x ∈ init, E.atoms x ⊆ P) {y : X} :
    y ∈ E.reachPool P init ↔
      ∃ x₀ ∈ init, ∃ w : List (S × Atom), (∀ p ∈ w, p.2 ∈ P) ∧ E.Run x₀ w y := by
  rw [reachPool, mem_explore_card_iff (E.poolSucc P) init
    (fun x hx => (E.mem_univ P x).mpr (hinit x hx)) (fun x hx => E.poolSucc_subset_univ hx)]
  simp only [reflTransGen_poolSucc_iff]

/-- **Decision of reachability.** If every configuration carries at most `k` atoms, the pool `P`
has more than `k` atoms, the initial configurations have their atoms in `P`, and `acc` is
equivariant, then an accepting configuration is reachable from an initial one iff the finite
set `E.reachPool P init` contains one. -/
theorem exists_accepting_run_iff (E : EffectiveTS Atom S X) (acc : X → Prop)
    (hacc : ∀ (π : Equiv.Perm Atom) (x : X), acc (π • x) ↔ acc x) {P : Finset Atom} {k : ℕ}
    (hk : ∀ x, (E.atoms x).card ≤ k) (hP : k < P.card) {init : Finset X}
    (hinit : ∀ x ∈ init, E.atoms x ⊆ P) :
    (∃ x₀ ∈ init, ∃ w y, E.Run x₀ w y ∧ acc y) ↔ ∃ y ∈ E.reachPool P init, acc y := by
  constructor
  · rintro ⟨x₀, hx₀, hrun⟩
    obtain ⟨w, y, hw, hr, hy⟩ :=
      (E.exists_accepting_run_iff_pool acc hacc hk hP (hinit x₀ hx₀)).mp hrun
    exact ⟨y, (E.mem_reachPool_iff hinit).mpr ⟨x₀, hx₀, w, hw, hr⟩, hy⟩
  · rintro ⟨y, hy, hacc⟩
    obtain ⟨x₀, hx₀, w, -, hr⟩ := (E.mem_reachPool_iff hinit).mp hy
    exact ⟨x₀, hx₀, w, y, hr, hacc⟩

end EffectiveTS

end Cslib.Automata.Register.EffectiveSynthesis
