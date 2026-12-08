/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.ZeroCFA.Constraints

/-!
# The cubic algorithm for closure-analysis constraints

The cubic algorithm of Møller and Schwartzbach, *Static Program Analysis*, February 2022 edition,
§9.2 (§10.2 in later editions), computes the least solution of a finite list of constraints of
the forms `t ∈ x` and `t ∈ x ⟹ y ⊆ z` over tokens `T` and variables `V`. It maintains a directed
graph on the variables whose edges are the inclusions found so far:

* `SolverState` holds, for every variable `x`, the tokens found so far (`sol x`, the source's
  `x.sol`), the successors of `x` in the graph (`succ x`, `x.succ`) and the conditional
  inclusions registered for `x` and each token while the guard token was absent (`cond x t`,
  `x.cond(t)`), retained after they fire, together with a worklist of pairs of a token and a
  variable (`work`, the source's `W`).
* `SolverState.addToken` and `SolverState.addEdge` are the source's procedures `addToken` and
  `addEdge`. `SolverState.propagate` runs the source's loop `propagate` by structural recursion
  on its fuel; the concrete tests use kernel-reducible equality instances.
* `SolverState.process` is the source's processing rule. A membership `t ∈ x` adds the token and
  propagates. A conditional inclusion `t ∈ x ⟹ y ⊆ z` calls `addEdge y z` and propagates if `t`
  is already in `x.sol`, and otherwise stores the pair `(y, z)` in `x.cond(t)`.
* `solve cs` processes the constraints of `cs` in order, giving each call of `propagate` the fuel
  `fuel cs`, and returns the tokens found for each variable.

Each pair of a token and a variable enters the worklist at most once, so the fuel suffices and
every call of `propagate` ends with an empty worklist (`work_run_take_eq_nil`). The result is the
least solution of the constraints (`solve_spec`), for any decidable tokens and variables and any
list, and in particular for the constraints of closure analysis (`solve_constraints`). The
running-time analysis of the source is not formalized.

## References

* A. Møller and M. I. Schwartzbach, *Static Program Analysis*, Aarhus University, February 2022
  edition, §9.2 *The Cubic Algorithm* (§10.2 in later editions); §5.3 for work-list algorithms.
* G. A. Kildall, *A unified approach to global program optimization*, POPL 1973, pp. 194–206.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.ZeroCFA

universe u v

/-- **The variables of a constraint.** `mem t x` mentions the variable `x`, and `cond t x y z`
mentions `x`, `y` and `z`. -/
def Constraint.vars {T : Type u} {V : Type v} : Constraint T V → List V
  | .mem _ x => [x]
  | .cond _ x y z => [x, y, z]

/-- **The state of the cubic algorithm.** For every variable `x`, the tokens found so far, the
successors of `x` in the inclusion graph and, for every token `t`, the conditional inclusions
registered for `x` and `t` while the guard token was absent (retained after they fire); and a
worklist of pairs of a token and a variable (Møller and Schwartzbach, *Static Program
Analysis*, §9.2). -/
structure SolverState (T : Type u) (V : Type v) : Type (max u v) where
  /-- The tokens found so far for each variable, the source's `x.sol`. -/
  sol : V → List T
  /-- The successors of each variable in the inclusion graph, the source's `x.succ`. -/
  succ : V → List V
  /-- The conditional inclusions registered for each variable and token while its guard token
  was absent, retained after firing: the source's `x.cond(t)`. -/
  cond : V → T → List (V × V)
  /-- The worklist of pairs of a token and a variable, the source's `W`. -/
  work : List (T × V)

namespace SolverState

/-- **The initial state of the cubic algorithm.** Every set of the algorithm is empty. -/
def init {T : Type u} {V : Type v} : SolverState T V where
  sol _ := []
  succ _ := []
  cond _ _ := []
  work := []

/-- **Adding a token.** `s.addToken t x` adds the token `t` to `x.sol` and the pair `(t, x)` to
the worklist, unless `t` is already in `x.sol`, in which case the state is unchanged. -/
def addToken {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V] (t : T) (x : V)
    (s : SolverState T V) : SolverState T V :=
  if t ∈ s.sol x then s
  else { s with sol := Function.update s.sol x (t :: s.sol x), work := (t, x) :: s.work }

/-- **Adding an edge.** `s.addEdge x y` adds `y` to the successors of `x` and adds every token of
`x.sol` to `y`, unless `x = y` or `y` is already a successor of `x`, in which case the state is
unchanged. -/
def addEdge {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V] (x y : V)
    (s : SolverState T V) : SolverState T V :=
  if x ≠ y ∧ y ∉ s.succ x then
    (s.sol x).foldl (fun s' t => s'.addToken t y)
      { s with succ := Function.update s.succ x (y :: s.succ x) }
  else s

/-- **One iteration of propagation.** For the pair `(t, x)` just removed from the worklist,
`s.propagateStep t x` calls `addEdge y z` for every registered pair `(y, z)` of `x.cond(t)`, and
then adds the token `t` to every successor of `x`. -/
def propagateStep {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V] (t : T) (x : V)
    (s : SolverState T V) : SolverState T V :=
  let s' := (s.cond x t).foldl (fun s' p => s'.addEdge p.1 p.2) s
  (s'.succ x).foldl (fun s'' y => s''.addToken t y) s'

/-- **Propagation with fuel.** `s.propagate n` runs at most `n` iterations of the source's loop
`propagate`: while the worklist is nonempty, it removes its first pair `(t, x)` and performs
`propagateStep t x`. -/
def propagate {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V] :
    ℕ → SolverState T V → SolverState T V
  | 0, s => s
  | n + 1, s =>
    match s.work with
    | [] => s
    | (t, x) :: w => propagate n ({ s with work := w }.propagateStep t x)

/-- **Processing a constraint.** `s.process n c` processes the constraint `c` by the source's
rule, with fuel `n` for propagation: for `mem t x` it adds the token `t` to `x` and propagates;
for `cond t x y z` it calls `addEdge y z` and propagates if `t ∈ x.sol`, and otherwise adds the
pair `(y, z)` to `x.cond(t)`. -/
def process {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V] (n : ℕ)
    (s : SolverState T V) : Constraint T V → SolverState T V
  | .mem t x => (s.addToken t x).propagate n
  | .cond t x y z =>
    if t ∈ s.sol x then (s.addEdge y z).propagate n
    else
      { s with
        cond := Function.update s.cond x (Function.update (s.cond x) t ((y, z) :: s.cond x t)) }

/-- **Running the algorithm.** `run n cs` processes the constraints of `cs` in order, starting
from the initial state, with fuel `n` for each propagation. -/
def run {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V] (n : ℕ)
    (cs : List (Constraint T V)) : SolverState T V :=
  cs.foldl (process n) init

end SolverState

/-- **Fuel.** `fuel cs` is the number of constraints of `cs` times the number of variable
occurrences in `cs`: it bounds the number of distinct pairs of a token and a variable of `cs`. -/
def fuel {T : Type u} {V : Type v} (cs : List (Constraint T V)) : ℕ :=
  cs.length * (cs.flatMap Constraint.vars).length

/-- **The cubic algorithm.** `solve cs x` lists the tokens found for the variable `x` after the
constraints of `cs` are processed in order, with fuel `fuel cs` for each propagation (Møller and
Schwartzbach, *Static Program Analysis*, §9.2). -/
def solve {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V]
    (cs : List (Constraint T V)) : V → List T :=
  (SolverState.run (fuel cs) cs).sol

/-- An invariant preserved by every step of a fold holds after the fold. -/
private theorem foldl_induction {α β : Type*} (f : β → α → β) (P : β → Prop) :
    ∀ (L : List α) (s : β), P s → (∀ s a, a ∈ L → P s → P (f s a)) → P (L.foldl f s)
  | [], _, h0, _ => h0
  | a :: L, s, h0, h =>
    foldl_induction f P L (f s a) (h s a List.mem_cons_self h0)
      (fun s b hb => h s b (List.mem_cons_of_mem a hb))

/-- The token of a constraint. -/
private def tokenOf {T : Type u} {V : Type v} : Constraint T V → T
  | .mem t _ => t
  | .cond t _ _ _ => t

/-- **Adding a token keeps the graph.** -/
private theorem succ_addToken {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V] (t : T)
    (x : V)
    (s : SolverState T V) : (s.addToken t x).succ = s.succ ∧ (s.addToken t x).cond = s.cond := by
  unfold SolverState.addToken
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- **Tokens after adding a token.** -/
private theorem mem_sol_addToken {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V]
    {t t' : T}
    {x w : V} {s : SolverState T V} :
    t' ∈ (s.addToken t x).sol w ↔ t' ∈ s.sol w ∨ (w = x ∧ t' = t) := by
  unfold SolverState.addToken
  split_ifs with h
  · constructor
    · exact Or.inl
    · rintro (h' | ⟨rfl, rfl⟩)
      · exact h'
      · exact h
  · simp only [Function.update_apply]
    split_ifs with hw
    · subst hw
      simp [or_comm]
    · simp [hw]

/-- **A pair is pushed only when its token is new.** -/
private theorem mem_work_addToken {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V] {t : T}
    {x : V} {s : SolverState T V} {p : T × V} :
    p ∈ (s.addToken t x).work ↔ p ∈ s.work ∨ (p = (t, x) ∧ t ∉ s.sol x) := by
  unfold SolverState.addToken
  split_ifs with h
  · simp [h]
  · simp [h, or_comm]

/-- **Solutions grow under adding a token.** -/
private theorem sol_subset_addToken {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V]
    (t : T)
    (x w : V) (s : SolverState T V) : s.sol w ⊆ (s.addToken t x).sol w :=
  fun _ h => mem_sol_addToken.2 (Or.inl h)

/-- The termination invariant. -/
private def TInv {T : Type u} {V : Type v} (A : Finset T) (B : Finset V)
    (s : SolverState T V) : Prop :=
  (∀ x, ∀ t ∈ s.sol x, t ∈ A ∧ x ∈ B) ∧ (∀ x, ∀ y ∈ s.succ x, y ∈ B) ∧
    (∀ x t, ∀ p ∈ s.cond x t, p.2 ∈ B) ∧ (∀ p ∈ s.work, p.1 ∈ s.sol p.2) ∧ s.work.Nodup

/-- The pairs not yet found plus the worklist. -/
private def remaining {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V] (A : Finset T)
    (B : Finset V) (s : SolverState T V) : ℕ :=
  ((A ×ˢ B).filter (fun p => p.1 ∉ s.sol p.2)).card + s.work.length

/-- **Adding a token pushes only a new pair.** It keeps the termination invariant and the count. -/
private theorem tinv_addToken {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V]
    {A : Finset T}
    {B : Finset V} {s : SolverState T V} {t : T} {x : V} (hs : TInv A B s) (ht : t ∈ A)
    (hx : x ∈ B) :
    TInv A B (s.addToken t x) ∧ remaining A B (s.addToken t x) = remaining A B s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  by_cases hm : t ∈ s.sol x
  · have he : s.addToken t x = s := by simp [SolverState.addToken, hm]
    rw [he]
    exact ⟨⟨h1, h2, h3, h4, h5⟩, rfl⟩
  · have hw : (s.addToken t x).work = (t, x) :: s.work := by simp [SolverState.addToken, hm]
    refine ⟨⟨fun w t' ht' => ?_, ?_, ?_, fun p hp => ?_, ?_⟩, ?_⟩
    · rcases mem_sol_addToken.1 ht' with ht' | ⟨rfl, rfl⟩
      · exact h1 w t' ht'
      · exact ⟨ht, hx⟩
    · rw [(succ_addToken t x s).1]
      exact h2
    · rw [(succ_addToken t x s).2]
      exact h3
    · rcases mem_work_addToken.1 hp with hp | ⟨rfl, -⟩
      · exact sol_subset_addToken t x _ s (h4 p hp)
      · exact mem_sol_addToken.2 (Or.inr ⟨rfl, rfl⟩)
    · rw [hw]
      exact h5.cons fun h => hm (h4 _ h)
    · have hf : (A ×ˢ B).filter (fun p => p.1 ∉ (s.addToken t x).sol p.2) =
          ((A ×ˢ B).filter (fun p => p.1 ∉ s.sol p.2)).erase (t, x) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_erase, mem_sol_addToken]
        constructor
        · rintro ⟨hp, hn⟩
          refine ⟨?_, hp, fun h => hn (Or.inl h)⟩
          rintro rfl
          exact hn (Or.inr ⟨rfl, rfl⟩)
        · rintro ⟨hne, hp, hn⟩
          refine ⟨hp, ?_⟩
          rintro (h | ⟨h₁, h₂⟩)
          · exact hn h
          · exact hne (Prod.ext h₂ h₁)
      have hmem : (t, x) ∈ (A ×ˢ B).filter (fun p => p.1 ∉ s.sol p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ht, hx⟩, hm⟩
      have hpos := Finset.card_pos.2 ⟨_, hmem⟩
      unfold remaining
      rw [hf, hw, Finset.card_erase_of_mem hmem, List.length_cons]
      omega

/-- **Adding an edge keeps the termination invariant and the count.** -/
private theorem tinv_addEdge {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V]
    {A : Finset T}
    {B : Finset V} {s : SolverState T V} {x y : V} (hs : TInv A B s) (hy : y ∈ B) :
    TInv A B (s.addEdge x y) ∧ remaining A B (s.addEdge x y) = remaining A B s := by
  unfold SolverState.addEdge
  split_ifs with h
  · have h₁ : TInv A B { s with succ := Function.update s.succ x (y :: s.succ x) } := by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hs
      refine ⟨h1, fun w z hz => ?_, h3, h4, h5⟩
      simp only [Function.update_apply] at hz
      split_ifs at hz with hw
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact hy
        · exact h2 x z hz
      · exact h2 w z hz
    exact foldl_induction (fun s' t => s'.addToken t y)
      (fun s' => TInv A B s' ∧ remaining A B s' = remaining A B s) (s.sol x) _ ⟨h₁, rfl⟩
      fun s' t ht ⟨h₂, h₃⟩ =>
        ⟨(tinv_addToken h₂ (hs.1 x t ht).1 hy).1, (tinv_addToken h₂ (hs.1 x t ht).1 hy).2.trans h₃⟩
  · exact ⟨hs, rfl⟩

/-- **One iteration keeps the termination invariant and the count.** -/
private theorem tinv_propagateStep {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V]
    {A : Finset T} {B : Finset V} {s : SolverState T V} {t : T} {x : V} (hs : TInv A B s)
    (ht : t ∈ A) :
    TInv A B (s.propagateStep t x) ∧ remaining A B (s.propagateStep t x) = remaining A B s := by
  have h₁ := foldl_induction (fun s' (p : V × V) => s'.addEdge p.1 p.2)
    (fun s' => TInv A B s' ∧ remaining A B s' = remaining A B s) (s.cond x t) s ⟨hs, rfl⟩
    fun s' p hp ⟨h₂, h₃⟩ =>
      ⟨(tinv_addEdge h₂ (hs.2.2.1 x t p hp)).1, (tinv_addEdge h₂ (hs.2.2.1 x t p hp)).2.trans h₃⟩
  dsimp only [SolverState.propagateStep]
  generalize (s.cond x t).foldl (fun s' p => s'.addEdge p.1 p.2) s = s₁ at h₁ ⊢
  exact foldl_induction (fun s'' y => s''.addToken t y)
    (fun s'' => TInv A B s'' ∧ remaining A B s'' = remaining A B s) (s₁.succ x) s₁ h₁
    fun s'' y hy h => by
      have h₄ := tinv_addToken h.1 ht (h₁.1.2.1 x y hy)
      exact ⟨h₄.1, h₄.2.trans h.2⟩

/-- **Propagation empties the worklist within its fuel.** -/
private theorem tinv_propagate {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V]
    {A : Finset T}
    {B : Finset V} (n : ℕ) :
    ∀ s : SolverState T V, TInv A B s → remaining A B s ≤ n →
      TInv A B (s.propagate n) ∧ (s.propagate n).work = [] := by
  induction n with
  | zero =>
    intro s hs hn
    rw [SolverState.propagate.eq_1]
    refine ⟨hs, List.eq_nil_of_length_eq_zero ?_⟩
    unfold remaining at hn
    omega
  | succ n ih =>
    rintro ⟨sol, succ, cond, work⟩ hs hn
    cases work with
    | nil =>
      have he : SolverState.propagate (n + 1) (⟨sol, succ, cond, []⟩ : SolverState T V) =
          ⟨sol, succ, cond, []⟩ := rfl
      rw [he]
      exact ⟨hs, rfl⟩
    | cons p w =>
      obtain ⟨t, x⟩ := p
      have he : SolverState.propagate (n + 1) (⟨sol, succ, cond, (t, x) :: w⟩ : SolverState T V) =
          SolverState.propagate n ((⟨sol, succ, cond, w⟩ : SolverState T V).propagateStep t x) :=
        rfl
      rw [he]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hs
      have hs₀ : TInv A B ⟨sol, succ, cond, w⟩ :=
        ⟨h1, h2, h3, fun p hp => h4 p (List.mem_cons_of_mem _ hp), (List.nodup_cons.1 h5).2⟩
      have ht : t ∈ A := (h1 x t (h4 (t, x) List.mem_cons_self)).1
      have hr : remaining A B ⟨sol, succ, cond, w⟩ + 1 =
          remaining A B ⟨sol, succ, cond, (t, x) :: w⟩ := by
        simp only [remaining, List.length_cons]
        omega
      have h₁ := tinv_propagateStep hs₀ ht (x := x)
      exact ih _ h₁.1 (by omega)

/-- **The count is at most the number of pairs.** -/
private theorem remaining_le {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V]
    {A : Finset T}
    {B : Finset V} {s : SolverState T V} (hs : TInv A B s) : remaining A B s ≤ (A ×ˢ B).card := by
  have hw : s.work.length ≤ ((A ×ˢ B).filter (fun p => p.1 ∈ s.sol p.2)).card := by
    rw [← List.toFinset_card_of_nodup hs.2.2.2.2]
    refine Finset.card_le_card fun p hp => ?_
    rw [List.mem_toFinset] at hp
    have h4 := hs.2.2.2.1 p hp
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 (hs.1 p.2 p.1 h4), h4⟩
  have hc := Finset.card_filter_add_card_filter_not (s := A ×ˢ B)
    (fun p : T × V => p.1 ∈ s.sol p.2)
  unfold remaining
  omega

/-- **Pending pairs after storing one.** -/
private theorem mem_cond_update {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V]
    {c : V → T → List (V × V)} {x w y z : V} {t t' : T} {p : V × V} :
    p ∈ Function.update c x (Function.update (c x) t ((y, z) :: c x t)) w t' ↔
      p ∈ c w t' ∨ (w = x ∧ t' = t ∧ p = (y, z)) := by
  rw [Function.update_apply]
  split_ifs with hw
  · subst hw
    rw [Function.update_apply]
    split_ifs with ht
    · subst ht
      simp [or_comm]
    · simp [ht]
  · simp [hw]

/-- **Processing a constraint of `cs` empties the worklist.** -/
private theorem process_tinv {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V]
    {cs : List (Constraint T V)} {c : Constraint T V} (hc : c ∈ cs) {s : SolverState T V}
    (hs : TInv (cs.map tokenOf).toFinset (cs.flatMap Constraint.vars).toFinset s)
    (hw : s.work = []) :
    TInv (cs.map tokenOf).toFinset (cs.flatMap Constraint.vars).toFinset (s.process (fuel cs) c) ∧
      (s.process (fuel cs) c).work = [] := by
  have hle : ∀ s', TInv (cs.map tokenOf).toFinset (cs.flatMap Constraint.vars).toFinset s' →
      remaining (cs.map tokenOf).toFinset (cs.flatMap Constraint.vars).toFinset s' ≤ fuel cs := by
    intro s' hs'
    refine (remaining_le hs').trans ?_
    rw [Finset.card_product, fuel]
    exact Nat.mul_le_mul ((List.toFinset_card_le _).trans (by simp)) (List.toFinset_card_le _)
  have hv : ∀ w ∈ c.vars, w ∈ (cs.flatMap Constraint.vars).toFinset :=
    fun w hw' => List.mem_toFinset.2 (List.mem_flatMap.2 ⟨c, hc, hw'⟩)
  have ht : tokenOf c ∈ (cs.map tokenOf).toFinset := List.mem_toFinset.2 (List.mem_map_of_mem hc)
  cases c with
  | mem t x =>
    have h₁ := (tinv_addToken hs ht (hv x (by simp [Constraint.vars]))).1
    exact tinv_propagate _ _ h₁ (hle _ h₁)
  | cond t x y z =>
    simp only [SolverState.process]
    split_ifs with h
    · have h₁ := (tinv_addEdge (x := y) hs (hv z (by simp [Constraint.vars]))).1
      exact tinv_propagate _ _ h₁ (hle _ h₁)
    · refine ⟨⟨hs.1, hs.2.1, fun w t' p hp => ?_, hs.2.2.2⟩, hw⟩
      rcases mem_cond_update.1 hp with hp | ⟨-, -, rfl⟩
      · exact hs.2.2.1 _ _ _ hp
      · exact hv z (by simp [Constraint.vars])

/-- **The fuel suffices.** For decidable tokens `T` and variables `V`, every list of constraints
`cs` and every `k`, the worklist is empty after the first `k` constraints of `cs` are processed
with fuel `fuel cs`: every call of `propagate` in the run of `solve cs` ends with an empty
worklist. -/
theorem work_run_take_eq_nil {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V]
    (cs : List (Constraint T V)) (k : ℕ) :
    (SolverState.run (fuel cs) (cs.take k)).work = [] := by
  have h₀ : TInv (cs.map tokenOf).toFinset (cs.flatMap Constraint.vars).toFinset
      (SolverState.init : SolverState T V) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [SolverState.init]
  exact (foldl_induction (SolverState.process (fuel cs))
    (fun s => TInv (cs.map tokenOf).toFinset (cs.flatMap Constraint.vars).toFinset s ∧ s.work = [])
    (cs.take k) SolverState.init ⟨h₀, rfl⟩
    fun s c hc ⟨h₁, h₂⟩ => process_tinv (List.mem_of_mem_take hc) h₁ h₂).2

/-- Solutions, successors and pending pairs only grow. -/
private def Grows {T : Type u} {V : Type v} (s s' : SolverState T V) : Prop :=
  (∀ w, s.sol w ⊆ s'.sol w) ∧ (∀ w, s.succ w ⊆ s'.succ w) ∧ (∀ w t, s.cond w t ⊆ s'.cond w t)

/-- Growth is reflexive. -/
private theorem Grows.refl {T : Type u} {V : Type v} (s : SolverState T V) : Grows s s :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ _ h => h⟩

/-- Growth is transitive. -/
private theorem Grows.trans {T : Type u} {V : Type v} {s₁ s₂ s₃ : SolverState T V}
    (h₁ : Grows s₁ s₂)
    (h₂ : Grows s₂ s₃) : Grows s₁ s₃ :=
  ⟨fun w _ h => h₂.1 w (h₁.1 w h), fun w _ h => h₂.2.1 w (h₁.2.1 w h),
    fun w t _ h => h₂.2.2 w t (h₁.2.2 w t h)⟩

/-- **Invariants of propagation.** An invariant kept by every iteration is kept by propagation. -/
private theorem propagate_induction {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V]
    (I : SolverState T V → Prop)
    (h : ∀ sol succ cond t x w, I ⟨sol, succ, cond, (t, x) :: w⟩ →
      I ((⟨sol, succ, cond, w⟩ : SolverState T V).propagateStep t x))
    (n : ℕ) : ∀ s : SolverState T V, I s → I (s.propagate n) := by
  induction n with
  | zero => intro s hs; exact hs
  | succ n ih =>
    rintro ⟨sol, succ, cond, work⟩ hs
    cases work with
    | nil => exact hs
    | cons p w =>
      obtain ⟨t, x⟩ := p
      have he : SolverState.propagate (n + 1) (⟨sol, succ, cond, (t, x) :: w⟩ : SolverState T V) =
          SolverState.propagate n ((⟨sol, succ, cond, w⟩ : SolverState T V).propagateStep t x) :=
        rfl
      rw [he]
      exact ih _ (h sol succ cond t x w hs)

/-- **Folding `addToken` over pairs.** -/
private theorem foldl_addToken {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V]
    (Q : List (T × V)) : ∀ s : SolverState T V,
    (Q.foldl (fun s q => s.addToken q.1 q.2) s).succ = s.succ ∧
    (Q.foldl (fun s q => s.addToken q.1 q.2) s).cond = s.cond ∧
    (∀ w t', t' ∈ (Q.foldl (fun s q => s.addToken q.1 q.2) s).sol w ↔
      t' ∈ s.sol w ∨ (t', w) ∈ Q) ∧
    (∀ p ∈ s.work, p ∈ (Q.foldl (fun s q => s.addToken q.1 q.2) s).work) ∧
    (∀ w t', t' ∈ (Q.foldl (fun s q => s.addToken q.1 q.2) s).sol w →
      t' ∈ s.sol w ∨ (t', w) ∈ (Q.foldl (fun s q => s.addToken q.1 q.2) s).work) := by
  induction Q with
  | nil => intro s; exact ⟨rfl, rfl, fun w t' => by simp, fun p hp => hp, fun w t' h => Or.inl h⟩
  | cons q Q ih =>
    intro s
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (s.addToken q.1 q.2)
    simp only [List.foldl_cons]
    refine ⟨h1.trans (succ_addToken _ _ s).1, h2.trans (succ_addToken _ _ s).2,
      fun w t' => ?_, fun p hp => h4 p (mem_work_addToken.2 (Or.inl hp)), fun w t' ht' => ?_⟩
    · rw [h3, mem_sol_addToken, List.mem_cons]
      constructor
      · rintro ((h | ⟨rfl, rfl⟩) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr h
    · rcases h5 w t' ht' with h | h
      · rcases mem_sol_addToken.1 h with h | ⟨rfl, rfl⟩
        · exact Or.inl h
        · by_cases hm : q.1 ∈ s.sol q.2
          · exact Or.inl hm
          · exact Or.inr (h4 _ (mem_work_addToken.2 (Or.inr ⟨rfl, hm⟩)))
      · exact Or.inr h

/-- **Adding an edge.** -/
private theorem addEdge_eq {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V] {x y : V}
    {s : SolverState T V} (h : x ≠ y ∧ y ∉ s.succ x) :
    s.addEdge x y = ((s.sol x).map fun t => (t, y)).foldl (fun s q => s.addToken q.1 q.2)
      { s with succ := Function.update s.succ x (y :: s.succ x) } := by
  rw [SolverState.addEdge, ite_eq_left h, List.foldl_map]

/-- **Calling `addEdge` grows the state; afterwards the endpoints are equal or the successor is
present.** -/
private theorem grows_addEdge {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V] (x y : V)
    (s : SolverState T V) :
    Grows s (s.addEdge x y) ∧ (x = y ∨ y ∈ (s.addEdge x y).succ x) := by
  by_cases h : x ≠ y ∧ y ∉ s.succ x
  · rw [addEdge_eq h]
    obtain ⟨h1, h2, h3, -, -⟩ := foldl_addToken ((s.sol x).map fun t => (t, y))
      { s with succ := Function.update s.succ x (y :: s.succ x) }
    refine ⟨⟨fun w t ht => (h3 w t).2 (Or.inl ht), fun w z hz => ?_, fun w t => ?_⟩, Or.inr ?_⟩
    · rw [h1]
      change z ∈ Function.update s.succ x (y :: s.succ x) w
      rw [Function.update_apply]
      split_ifs with hw
      · subst hw
        exact List.mem_cons_of_mem _ hz
      · exact hz
    · rw [h2]
    · rw [h1]
      change y ∈ Function.update s.succ x (y :: s.succ x) x
      rw [Function.update_self]
      exact List.mem_cons_self
  · rw [SolverState.addEdge, ite_eq_right h]
    refine ⟨Grows.refl s, ?_⟩
    by_cases hxy : x = y
    · exact Or.inl hxy
    · exact Or.inr (by simpa [hxy] using h)

/-- **Adding a token grows the state.** -/
private theorem grows_addToken {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V] (t : T)
    (x : V)
    (s : SolverState T V) : Grows s (s.addToken t x) := by
  refine ⟨fun w => sol_subset_addToken t x w s, fun w => ?_, fun w t' => ?_⟩
  · rw [(succ_addToken t x s).1]
  · rw [(succ_addToken t x s).2]

/-- **One iteration grows the state.** -/
private theorem grows_propagateStep {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V]
    (t : T)
    (x : V) (s : SolverState T V) : Grows s (s.propagateStep t x) := by
  have h₁ := foldl_induction (fun s' (p : V × V) => s'.addEdge p.1 p.2) (fun s' => Grows s s')
    (s.cond x t) s (Grows.refl s) fun s' p _ h => h.trans (grows_addEdge p.1 p.2 s').1
  dsimp only [SolverState.propagateStep]
  generalize (s.cond x t).foldl (fun s' p => s'.addEdge p.1 p.2) s = s₁ at h₁ ⊢
  exact foldl_induction (fun s'' y => s''.addToken t y) (fun s'' => Grows s s'') (s₁.succ x) s₁ h₁
    fun s'' y _ h => h.trans (grows_addToken t y s'')

/-- **Propagation grows the state.** -/
private theorem grows_propagate {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V] (n : ℕ)
    (s : SolverState T V) : Grows s (s.propagate n) :=
  propagate_induction (Grows s) (fun sol succ cond t x w h => h.trans
    (grows_propagateStep t x ⟨sol, succ, cond, w⟩)) n s (Grows.refl s)

/-- A processed constraint is accounted for. -/
private def DoneC {T : Type u} {V : Type v} (s : SolverState T V) : Constraint T V → Prop
  | .mem t x => t ∈ s.sol x
  | .cond t x y z => (y, z) ∈ s.cond x t ∨ y = z ∨ z ∈ s.succ y

/-- An accounted constraint stays accounted for as the state grows. -/
private theorem DoneC.mono {T : Type u} {V : Type v} {s s' : SolverState T V} (h : Grows s s') :
    ∀ {c : Constraint T V}, DoneC s c → DoneC s' c
  | .mem t x, hc => h.1 x hc
  | .cond t x y z, hc => by
    rcases hc with hc | hc | hc
    · exact Or.inl (h.2.2 x t hc)
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (h.2.1 y hc))

/-- **Processing a constraint grows the state and accounts for it.** -/
private theorem process_grows_done {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V] (n : ℕ)
    (s : SolverState T V) (c : Constraint T V) :
    Grows s (s.process n c) ∧ DoneC (s.process n c) c := by
  cases c with
  | mem t x =>
    refine ⟨(grows_addToken t x s).trans (grows_propagate n _), ?_⟩
    exact (grows_propagate n _).1 x (mem_sol_addToken.2 (Or.inr ⟨rfl, rfl⟩))
  | cond t x y z =>
    simp only [SolverState.process]
    split_ifs with h
    · obtain ⟨hg, he⟩ := grows_addEdge y z s
      refine ⟨hg.trans (grows_propagate n _), ?_⟩
      rcases he with he | he
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr ((grows_propagate n _).2.1 y he))
    · refine ⟨⟨fun w _ h => h, fun w _ h => h, fun w t' p hp => ?_⟩, ?_⟩
      · exact mem_cond_update.2 (Or.inl hp)
      · exact Or.inl (mem_cond_update.2 (Or.inr ⟨rfl, rfl, rfl⟩))

/-- Everything found is in the solution `σ`. -/
private def Below {T : Type u} {V : Type v} (σ : V → Set T) (s : SolverState T V) : Prop :=
  (∀ w, ∀ t ∈ s.sol w, t ∈ σ w) ∧ (∀ w, ∀ z ∈ s.succ w, σ w ⊆ σ z) ∧
    (∀ w t, ∀ p ∈ s.cond w t, t ∈ σ w → σ p.1 ⊆ σ p.2) ∧ ∀ p ∈ s.work, p.1 ∈ σ p.2

/-- **Adding a token of `σ` stays below `σ`.** -/
private theorem below_addToken {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V]
    {σ : V → Set T} {s : SolverState T V} {t : T} {x : V} (h : Below σ s) (ht : t ∈ σ x) :
    Below σ (s.addToken t x) := by
  refine ⟨fun w t' ht' => ?_, ?_, ?_, fun p hp => ?_⟩
  · rcases mem_sol_addToken.1 ht' with ht' | ⟨rfl, rfl⟩
    · exact h.1 w t' ht'
    · exact ht
  · rw [(succ_addToken t x s).1]
    exact h.2.1
  · rw [(succ_addToken t x s).2]
    exact h.2.2.1
  · rcases mem_work_addToken.1 hp with hp | ⟨rfl, -⟩
    · exact h.2.2.2 p hp
    · exact ht

/-- **Adding an edge allowed by `σ` stays below `σ`.** -/
private theorem below_addEdge {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V]
    {σ : V → Set T} {s : SolverState T V} {x y : V} (h : Below σ s) (hxy : σ x ⊆ σ y) :
    Below σ (s.addEdge x y) := by
  unfold SolverState.addEdge
  split_ifs with hg
  · have h₁ : Below σ { s with succ := Function.update s.succ x (y :: s.succ x) } := by
      refine ⟨h.1, fun w z hz => ?_, h.2.2.1, h.2.2.2⟩
      simp only [Function.update_apply] at hz
      split_ifs at hz with hw
      · subst hw
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hxy
        · exact h.2.1 w z hz
      · exact h.2.1 w z hz
    exact foldl_induction (fun s' t => s'.addToken t y) (Below σ) (s.sol x) _ h₁
      fun s' t ht h' => below_addToken h' (hxy (h.1 x t ht))
  · exact h

/-- **One iteration stays below `σ`.** -/
private theorem below_propagateStep {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V]
    {σ : V → Set T} {s : SolverState T V} {t : T} {x : V} (h : Below σ s) (ht : t ∈ σ x) :
    Below σ (s.propagateStep t x) := by
  have h₁ := foldl_induction (fun s' (p : V × V) => s'.addEdge p.1 p.2) (Below σ) (s.cond x t) s h
    fun s' p hp h' => below_addEdge h' (h.2.2.1 x t p hp ht)
  dsimp only [SolverState.propagateStep]
  generalize (s.cond x t).foldl (fun s' p => s'.addEdge p.1 p.2) s = s₁ at h₁ ⊢
  exact foldl_induction (fun s'' y => s''.addToken t y) (Below σ) (s₁.succ x) s₁ h₁
    fun s'' y hy h' => below_addToken h' (h₁.2.1 x y hy ht)

/-- **Propagation stays below `σ`.** -/
private theorem below_propagate {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V]
    {σ : V → Set T} (n : ℕ) (s : SolverState T V) (h : Below σ s) : Below σ (s.propagate n) :=
  propagate_induction (Below σ) (fun _ _ _ t x _ h => below_propagateStep
    ⟨h.1, h.2.1, h.2.2.1, fun p hp => h.2.2.2 p (List.mem_cons_of_mem _ hp)⟩
    (h.2.2.2 (t, x) List.mem_cons_self)) n s h

/-- **Processing a constraint of `cs` stays below a solution of `cs`.** -/
private theorem below_process {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V]
    {σ : V → Set T} {cs : List (Constraint T V)} (hσ : IsSolution cs σ) (n : ℕ)
    {c : Constraint T V} (hc : c ∈ cs) {s : SolverState T V} (h : Below σ s) :
    Below σ (s.process n c) := by
  cases c with
  | mem t x => exact below_propagate n _ (below_addToken h (hσ _ hc))
  | cond t x y z =>
    simp only [SolverState.process]
    split_ifs with ht
    · exact below_propagate n _ (below_addEdge h (hσ _ hc (h.1 x t ht)))
    · refine ⟨h.1, h.2.1, fun w t' p hp => ?_, h.2.2.2⟩
      rcases mem_cond_update.1 hp with hp | ⟨rfl, rfl, rfl⟩
      · exact h.2.2.1 w t' p hp
      · exact hσ _ hc

/-- Edges and pending pairs are closed, up to the pairs of `W`. -/
private def ClosedW {T : Type u} {V : Type v} (s : SolverState T V) (W : List (T × V)) : Prop :=
  (∀ y, ∀ z ∈ s.succ y, ∀ t ∈ s.sol y, t ∈ s.sol z ∨ (t, y) ∈ W) ∧
    ∀ x t, ∀ p ∈ s.cond x t, t ∈ s.sol x → (t, x) ∈ W ∨ p.1 = p.2 ∨ p.2 ∈ s.succ p.1

/-- **Closure survives growth** that pushes every new token. -/
private theorem closedW_mono {T : Type u} {V : Type v} {s s' : SolverState T V} {X : List (T × V)}
    (h : ClosedW s (X ++ s.work)) (hsol : ∀ w t, t ∈ s'.sol w → t ∈ s.sol w ∨ (t, w) ∈ s'.work)
    (hg : Grows s s') (hwork : ∀ p ∈ s.work, p ∈ s'.work)
    (hnew : ∀ w, ∀ z ∈ s'.succ w, z ∉ s.succ w → ∀ t ∈ s'.sol w, t ∈ s'.sol z ∨ (t, w) ∈ s'.work)
    (hcond : ∀ w t, ∀ p ∈ s'.cond w t, p ∈ s.cond w t ∨ t ∉ s'.sol w) :
    ClosedW s' (X ++ s'.work) := by
  refine ⟨fun y z hz t ht => ?_, fun x t p hp ht => ?_⟩
  · by_cases hzo : z ∈ s.succ y
    · rcases hsol y t ht with ht | ht
      · rcases h.1 y z hzo t ht with h' | h'
        · exact Or.inl (hg.1 z h')
        · rcases List.mem_append.1 h' with h' | h'
          · exact Or.inr (List.mem_append_left _ h')
          · exact Or.inr (List.mem_append_right _ (hwork _ h'))
      · exact Or.inr (List.mem_append_right _ ht)
    · rcases hnew y z hz hzo t ht with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_append_right _ h')
  · rcases hcond x t p hp with hp | hp
    · rcases hsol x t ht with ht | ht
      · rcases h.2 x t p hp ht with h' | h' | h'
        · rcases List.mem_append.1 h' with h' | h'
          · exact Or.inl (List.mem_append_left _ h')
          · exact Or.inl (List.mem_append_right _ (hwork _ h'))
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (hg.2.1 _ h'))
      · exact Or.inl (List.mem_append_right _ ht)
    · exact absurd ht hp

/-- **Adding tokens keeps closure.** -/
private theorem closedW_foldl_addToken {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V]
    {s : SolverState T V} {X : List (T × V)} (Q : List (T × V)) (h : ClosedW s (X ++ s.work)) :
    ClosedW (Q.foldl (fun s q => s.addToken q.1 q.2) s)
      (X ++ (Q.foldl (fun s q => s.addToken q.1 q.2) s).work) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := foldl_addToken Q s
  refine closedW_mono h h5 ⟨fun w t ht => (h3 w t).2 (Or.inl ht), fun w => ?_, fun w t => ?_⟩ h4
    (fun w z hz hzo => absurd (h1 ▸ hz) hzo) (fun w t p hp => Or.inl (h2 ▸ hp))
  · rw [h1]
  · rw [h2]

/-- **Adding an edge keeps closure.** -/
private theorem closedW_addEdge {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V]
    {s : SolverState T V} {X : List (T × V)} (x y : V) (h : ClosedW s (X ++ s.work)) :
    ClosedW (s.addEdge x y) (X ++ (s.addEdge x y).work) := by
  by_cases hg : x ≠ y ∧ y ∉ s.succ x
  · have hge := (grows_addEdge x y s).1
    rw [addEdge_eq hg] at hge ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := foldl_addToken ((s.sol x).map fun t => (t, y))
      { s with succ := Function.update s.succ x (y :: s.succ x) }
    refine closedW_mono h (fun w t ht => ?_) hge h4 (fun w z hz hzo t ht => ?_)
      (fun w t p hp => Or.inl (h2 ▸ hp))
    · exact h5 w t ht
    · rw [h1] at hz
      change z ∈ Function.update s.succ x (y :: s.succ x) w at hz
      rw [Function.update_apply] at hz
      split_ifs at hz with hw
      · subst hw
        rcases List.mem_cons.1 hz with rfl | hz
        · refine Or.inl ((h3 z t).2 (Or.inr ?_))
          rcases (h3 w t).1 ht with ht | ht
          · exact List.mem_map.2 ⟨t, ht, rfl⟩
          · obtain ⟨t', -, he⟩ := List.mem_map.1 ht
            exact absurd (Prod.mk.inj he).2.symm hg.1
        · exact absurd hz hzo
      · exact absurd hz hzo
  · rw [SolverState.addEdge, ite_eq_right hg]
    exact h

/-- **One iteration discharges its pair.** -/
private theorem closedW_propagateStep {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V]
    {s : SolverState T V} {t : T} {x : V} (h : ClosedW s ((t, x) :: s.work)) :
    ClosedW (s.propagateStep t x) (s.propagateStep t x).work := by
  -- the registered pairs of `x` and `t` are passed to `addEdge`
  have hedge : ∀ (L : List (V × V)) (s' : SolverState T V), ∀ p ∈ L,
      p.1 = p.2 ∨ p.2 ∈ (L.foldl (fun s' p => s'.addEdge p.1 p.2) s').succ p.1 := by
    intro L
    induction L with
    | nil => intro s' p hp; simp at hp
    | cons q L ih =>
      intro s' p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · rcases (grows_addEdge p.1 p.2 s').2 with he | he
        · exact Or.inl he
        · refine Or.inr ((foldl_induction (fun s' (p : V × V) => s'.addEdge p.1 p.2)
            (fun s'' => Grows (s'.addEdge p.1 p.2) s'') L _ (Grows.refl _)
            fun s'' q _ hq => hq.trans (grows_addEdge q.1 q.2 s'').1).2.1 _ he)
      · exact ih _ p hp
  have hcond : ∀ (L : List (V × V)) (s' : SolverState T V),
      (L.foldl (fun s' p => s'.addEdge p.1 p.2) s').cond = s'.cond := by
    intro L
    induction L with
    | nil => intro s'; rfl
    | cons q L ih =>
      intro s'
      rw [List.foldl_cons, ih]
      by_cases hg : q.1 ≠ q.2 ∧ q.2 ∉ s'.succ q.1
      · rw [addEdge_eq hg]
        exact (foldl_addToken _ _).2.1
      · rw [SolverState.addEdge, ite_eq_right hg]
  have h₁ := foldl_induction (fun s' (p : V × V) => s'.addEdge p.1 p.2)
    (fun s' => ClosedW s' ([(t, x)] ++ s'.work)) (s.cond x t) s h
    fun s' p _ h' => closedW_addEdge p.1 p.2 h'
  have he₁ := hedge (s.cond x t) s
  have hc₁ := hcond (s.cond x t) s
  dsimp only [SolverState.propagateStep]
  generalize (s.cond x t).foldl (fun s' p => s'.addEdge p.1 p.2) s = s₁ at h₁ he₁ hc₁ ⊢
  have hfold : (s₁.succ x).foldl (fun s'' y => s''.addToken t y) s₁ =
      ((s₁.succ x).map fun y => (t, y)).foldl (fun s q => s.addToken q.1 q.2) s₁ := by
    rw [List.foldl_map]
  rw [hfold]
  have h₂ := closedW_foldl_addToken ((s₁.succ x).map fun y => (t, y)) h₁
  obtain ⟨k1, k2, k3, -, -⟩ := foldl_addToken ((s₁.succ x).map fun y => (t, y)) s₁
  generalize ((s₁.succ x).map fun y => (t, y)).foldl (fun s q => s.addToken q.1 q.2) s₁ = s₂
    at h₂ k1 k2 k3 ⊢
  refine ⟨fun y z hz t' ht' => ?_, fun x' t' p hp ht' => ?_⟩
  · rcases h₂.1 y z hz t' ht' with h' | h'
    · exact Or.inl h'
    · rcases List.mem_cons.1 h' with h' | h'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        exact Or.inl ((k3 z t').2 (Or.inr (List.mem_map.2 ⟨z, k1 ▸ hz, rfl⟩)))
      · exact Or.inr h'
  · rcases h₂.2 x' t' p hp ht' with h' | h' | h'
    · rcases List.mem_cons.1 h' with h' | h'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        rw [k2, hc₁] at hp
        rcases he₁ p hp with he | he
        · exact Or.inr (Or.inl he)
        · exact Or.inr (Or.inr (k1 ▸ he))
      · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')

/-- **Propagation keeps closure.** -/
private theorem closedW_propagate {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V] (n : ℕ)
    (s : SolverState T V) (h : ClosedW s s.work) : ClosedW (s.propagate n) (s.propagate n).work :=
  propagate_induction (fun s' => ClosedW s' s'.work) (fun sol succ cond _ _ w h =>
    closedW_propagateStep (s := ⟨sol, succ, cond, w⟩) h) n s h

/-- **Processing a constraint keeps closure.** -/
private theorem closedW_process {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V] (n : ℕ)
    (c : Constraint T V) {s : SolverState T V} (h : ClosedW s s.work) :
    ClosedW (s.process n c) (s.process n c).work := by
  cases c with
  | mem t x =>
    have h₁ := closedW_foldl_addToken (X := []) [(t, x)] h
    exact closedW_propagate n _ h₁
  | cond t x y z =>
    simp only [SolverState.process]
    split_ifs with ht
    · exact closedW_propagate n _ (closedW_addEdge (X := []) y z h)
    · refine closedW_mono (X := []) h (fun w t' ht' => Or.inl ht') ⟨fun w _ h => h,
        fun w _ h => h, fun w t' p hp => mem_cond_update.2 (Or.inl hp)⟩ (fun p hp => hp)
        (fun w z hz hzo => absurd hz hzo) (fun w t' p hp => ?_)
      rcases mem_cond_update.1 hp with hp | ⟨rfl, rfl, rfl⟩
      · exact Or.inl hp
      · exact Or.inr ht

/-- **The cubic algorithm computes the least solution.** For decidable tokens `T` and variables
`V` and every list of constraints `cs`, the tokens that `solve cs` lists for a variable `x` are
exactly those of the least solution of `cs` at `x`. -/
theorem solve_spec {T : Type u} {V : Type v} [DecidableEq T] [DecidableEq V]
    (cs : List (Constraint T V)) (x : V) : {t | t ∈ solve cs x} = leastSolution cs x := by
  -- the run, its invariants and its empty worklist
  have hrun : ∀ (l : List (Constraint T V)) (s : SolverState T V), ClosedW s s.work →
      Below (leastSolution cs) s → (∀ c ∈ l, c ∈ cs) →
      ClosedW (l.foldl (SolverState.process (fuel cs)) s)
        (l.foldl (SolverState.process (fuel cs)) s).work ∧
      Below (leastSolution cs) (l.foldl (SolverState.process (fuel cs)) s) ∧
      ∀ c ∈ l, DoneC (l.foldl (SolverState.process (fuel cs)) s) c := by
    intro l
    induction l with
    | nil => intro s h₁ h₂ _; exact ⟨h₁, h₂, fun c hc => by simp at hc⟩
    | cons c l ih =>
      intro s h₁ h₂ hl
      obtain ⟨k1, k2, k3⟩ := ih (s.process (fuel cs) c) (closedW_process _ c h₁)
        (below_process (isSolution_leastSolution cs) _ (hl c List.mem_cons_self) h₂)
        fun c' hc' => hl c' (List.mem_cons_of_mem _ hc')
      refine ⟨k1, k2, fun c' hc' => ?_⟩
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact DoneC.mono (foldl_induction (SolverState.process (fuel cs))
          (fun s'' => Grows (s.process (fuel cs) c') s'') l _ (Grows.refl _)
          fun s'' c'' _ hs => hs.trans (process_grows_done _ s'' c'').1)
          (process_grows_done _ s c').2
      · exact k3 c' hc'
  have h₀ : ClosedW (SolverState.init : SolverState T V) SolverState.init.work :=
    ⟨fun y z hz => by simp [SolverState.init] at hz,
      fun x t p hp => by simp [SolverState.init] at hp⟩
  have hb₀ : Below (leastSolution cs) (SolverState.init : SolverState T V) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [SolverState.init]
  obtain ⟨k1, k2, k3⟩ := hrun cs SolverState.init h₀ hb₀ fun c hc => hc
  have hw : (SolverState.run (fuel cs) cs).work = [] := by
    simpa using work_run_take_eq_nil cs cs.length
  change ClosedW (SolverState.run (fuel cs) cs) (SolverState.run (fuel cs) cs).work at k1
  change Below (leastSolution cs) (SolverState.run (fuel cs) cs) at k2
  change ∀ c ∈ cs, DoneC (SolverState.run (fuel cs) cs) c at k3
  rw [hw] at k1
  apply Set.Subset.antisymm
  · intro t ht
    exact k2.1 x t ht
  · have hsol : IsSolution cs (fun w => {t | t ∈ solve cs w}) := by
      intro c hc
      cases c with
      | mem t w => exact k3 _ hc
      | cond t w y z =>
        intro ht u hu
        have hd := k3 _ hc
        have hedge : y = z ∨ z ∈ (SolverState.run (fuel cs) cs).succ y := by
          rcases hd with hd | hd | hd
          · rcases k1.2 w t (y, z) hd ht with h' | h' | h'
            · simp at h'
            · exact Or.inl h'
            · exact Or.inr h'
          · exact Or.inl hd
          · exact Or.inr hd
        rcases hedge with rfl | hz
        · exact hu
        · rcases k1.1 y z hz u hu with h' | h'
          · exact h'
          · simp at h'
    exact leastSolution_le hsol x

/-- **The cubic algorithm computes the least solution of closure analysis.** For a program `P`
over decidable names `Var` and labels `Lab`, the labels that `solve (constraints P)` lists for a
constraint variable `w` are exactly those of the least solution of the closure-analysis
constraints of `P` at `w`. -/
theorem solve_constraints {Var : Type u} {Lab : Type v} [DecidableEq Var] [DecidableEq Lab]
    (P : Tm Var Lab) (w : Tok Var Lab) :
    {l | l ∈ solve (constraints P) w} = leastSolution (constraints P) w := by
  exact solve_spec (constraints P) w

end Cslib.Languages.LambdaCalculus.ZeroCFA
