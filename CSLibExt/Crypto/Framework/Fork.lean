/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Presampling

/-!
# Forking an oracle algorithm at a fresh query of the lazy random oracle

An adversary `A` gets coins `s` and queries a random oracle with answers in a finite set `α`; it
outputs nothing, or a position `p : Fin Q` and an output `y`. It runs against the lazy random
oracle of `CSLibExt.Crypto.Framework.LazySampling` simulated from a tape `t : Fin Q → α` of
presampled answers, as in `OracleComp.runLazy`: a memo table answers a repeated query, and the
fresh query asked when the query counter is `m`, while `m < Q`, gets the answer `t m`, which the
table records; a fresh query at or beyond `Q` stops the run with its default, where an
unrestricted lazy random oracle would answer it.
A position is a value of the query counter. A run *names `p` at a fresh query* when it outputs
`p` and the query it asked when the counter was `p` was fresh (`namesFreshAt`).

The forking algorithm (Pointcheval and Stern; Bellare and Neven) runs `A` on coins `s` and a
uniform tape `t`. When the run names a position `p` at a fresh query, it reruns `A` on the same
coins with the tape `forkTape p t t'`, which keeps the answers of `t` before position `p` and takes
the answers of a fresh uniform tape `t'` from position `p` on. It succeeds when the rerun names the
same position and the forked query got a new answer, `t p ≠ t' p`, and then returns `p` and both
outputs (`fork`).

## Main definitions

* `forkTape p t t'`: the tape of the rerun.
* `OracleComp.runLazyUntil t p n T c`: the memo table and the rest of the computation when the
  counter of `OracleComp.runLazy t d n T c` reaches `p`; `OracleComp.freshQueryAt t p n T c` is
  the query asked there, if it is fresh.
* `namesFreshAt A s t p`, `forkWith A s t t'` and `fork X A`: a run naming `p` at a fresh query,
  one forking experiment on given coins and tapes, and the forking algorithm with coins from `X`.
* `replayInput X` and `replayBit A p`: coins, a tape and a uniform table of suffix tapes, and the
  test that a run names `p` at a fresh query when its answer at `p` is `v` and its later answers
  are the suffix tape that the table gives `v`.

## Main results

* **Marginals.** For a fixed position the rerun's tape is uniform
  (`uniformOfFintype_bind_map_forkTape`), so the rerun alone has the output distribution of the
  original run (`OracleComp.map_runLazy_forkTape`); for an algorithm that cannot exhaust the tape,
  both are its run against the lazy random oracle
  (`OracleComp.map_runLazy_forkTape_eq_lazyRF_of_isQueryBounded_of_add_le`).
* **Query index.** The state of a run at counter `p` depends only on the answers before `p`
  (`OracleComp.runLazyUntil_congr`, `OracleComp.freshQueryAt_forkTape`), and the run resumes from
  it (`OracleComp.runLazy_eq_of_runLazyUntil`). So if the original run reaches `p` asking a
  query not recorded in its table, the rerun
  reaches `p` with the same memo table and the same fresh query; they answer it with `t p` and
  `t' p` and continue on `t` and `t'`
  (`OracleComp.runLazy_forkTape_of_runLazyUntil_of_lookup_eq_none`). Every successful fork
  comes from two such runs
  on the same coins (`exists_of_mem_support_fork`).
* **Replay in rewinding form.** The probability that a run names `p` at a fresh query and the
  probability that the fork succeeds at `p` are the two probabilities of the rewinding lemma
  (`sq_sub_div_card_le_winProb_rewind` in `CSLibExt.Crypto.Framework.Rewinding`) for the
  distribution `replayInput X` and the tests `replayBit A p` (`winProb_namesFreshAt_eq`,
  `winProb_fork_eq`).

## References

* D. Pointcheval and J. Stern, *Security arguments for digital signatures and blind signatures*,
  Journal of Cryptology 13(3), 2000.
* M. Bellare and G. Neven, *Multi-signatures in the plain public-key model and a general forking
  lemma*, ACM CCS 2006.
-/

@[expose] public section

namespace Cslib.Crypto.Framework

open LazySampling Cslib.Probability.PMF

/-- **The tape of the rerun forked at position `p`.** It keeps the answers `t i` of the original
tape at the positions `i < p` and takes the answers `t' i` of a fresh tape at the positions
`i ≥ p`. -/
def forkTape {Q : ℕ} {α : Type*} (p : Fin Q) (t t' : Fin Q → α) : Fin Q → α :=
  fun i => if i < p then t i else t' i

namespace OracleComp

/-- **The state of a run against a lazy table when its counter reaches `p`.** Run `c` as
`runLazy t d n T c` does, from counter `n` with the table `T`. If the counter reaches `p`, the
result is `some (T', c')`: `T'` is the table at that moment, which records the answers given so
far, and `c'` is the rest of the computation, which asks its next query, if any, at counter `p`.
The result is `none` if the run stops before: it outputs, or it asks a fresh query when the tape
is exhausted. -/
def runLazyUntil {P α β : Type*} [DecidableEq P] {Q : ℕ} (t : Fin Q → α) (p : ℕ) :
    ℕ → Table P α → OracleComp P α β → Option (Table P α × OracleComp P α β)
  | n, T, .pure b => if n = p then some (T, .pure b) else none
  | n, T, .liftBind x k =>
    if n = p then some (T, .liftBind x k)
    else
      match T x with
      | some a => runLazyUntil t p (n + 1) T (k a)
      | none =>
        if h : n < Q then
          runLazyUntil t p (n + 1) (fun x' => if x' = x then some (t ⟨n, h⟩) else T x')
            (k (t ⟨n, h⟩))
        else none

/-- **The fresh query at counter `p`.** In the run `runLazy t d n T c`, the query asked when the
counter is `p`, provided the run gets there, asks a query there, and that query is fresh: the
table at that moment does not record it (from the empty table: no earlier query asked it).
Otherwise `none`. -/
def freshQueryAt {P α β : Type*} [DecidableEq P] {Q : ℕ} (t : Fin Q → α) (p n : ℕ)
    (T : Table P α) (c : OracleComp P α β) : Option P :=
  match runLazyUntil t p n T c with
  | some (T', .liftBind x _) => if (T' x).isNone then some x else none
  | _ => none

end OracleComp

/-- **A run names position `p` at a fresh query.** The run of `A` on coins `s` against the lazy
table with presampled answers `t`, from counter `0` with the empty table, outputs the position `p`,
and the query it asked when the counter was `p` was fresh. -/
def namesFreshAt {S P α β : Type*} [DecidableEq P] {Q : ℕ}
    (A : S → OracleComp P α (Option (Fin Q × β))) (s : S) (t : Fin Q → α) (p : Fin Q) : Bool :=
  decide ((OracleComp.runLazy t none 0 Table.empty (A s)).map Prod.fst = some p) &&
    (OracleComp.freshQueryAt t p 0 Table.empty (A s)).isSome

/-- **One forking experiment.** Run `A` on coins `s` with the tape `t`. If it outputs a position
`p` and an output `y`, rerun it on the same coins with the tape `forkTape p t t'`. The experiment
succeeds, with result `some (p, y, y')`, when the query of the first run at counter `p` was fresh,
the rerun outputs the same position `p` and an output `y'`, and the forked query got a new answer,
`t p ≠ t' p`; otherwise the result is `none`. -/
def forkWith {S P α β : Type*} [DecidableEq P] [DecidableEq α] {Q : ℕ}
    (A : S → OracleComp P α (Option (Fin Q × β))) (s : S) (t t' : Fin Q → α) :
    Option (Fin Q × β × β) :=
  match OracleComp.runLazy t none 0 Table.empty (A s) with
  | none => none
  | some (p, y) =>
    match OracleComp.runLazy (forkTape p t t') none 0 Table.empty (A s) with
    | none => none
    | some (p', y') =>
      if (OracleComp.freshQueryAt t p 0 Table.empty (A s)).isSome ∧ p' = p ∧ t p ≠ t' p then
        some (p, y, y')
      else none

/-- **The forking algorithm**, in the fresh-query specialization used here (Pointcheval and
Stern; the algorithm `F_A` of Bellare and Neven's general forking lemma). Draw coins `s`
from `X` and independent uniform tapes `t` and `t'`, and run
the forking experiment `forkWith A s t t'`: run `A` against the lazy random oracle that answers
fresh queries from `t`; if the run names a position `p` at a fresh query, rerun `A` on the same
coins with the answers of `t` before position `p` and the answers of `t'` from position `p` on;
succeed when the rerun names the same position and `t p ≠ t' p`, and then return `p` and both
outputs. The tapes are finite: a run that asks a fresh query at or beyond counter `Q` stops
with its default (`none` here), where an unrestricted lazy random oracle would answer it. -/
noncomputable def fork {S P α β : Type*} [DecidableEq P] [Fintype α] [Nonempty α] [DecidableEq α]
    {Q : ℕ} (X : PMF S) (A : S → OracleComp P α (Option (Fin Q × β))) :
    PMF (Option (Fin Q × β × β)) :=
  X.bind fun s => (uniformOfFintype (Fin Q → α)).bind fun t =>
    (uniformOfFintype (Fin Q → α)).map (forkWith A s t)

/-- **Coins, a tape and a table of suffix tapes.** Draw coins `s` from `X`, a uniform tape `t` and,
independently, a uniform function `σ : α → (Fin Q → α)`, which gives each possible answer `v` at
the forked position its own tape `σ v` of later answers. -/
noncomputable def replayInput {S α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] {Q : ℕ}
    (X : PMF S) : PMF (S × (Fin Q → α) × (α → Fin Q → α)) :=
  X.bind fun s => (uniformOfFintype (Fin Q → α)).bind fun t =>
    (uniformOfFintype (α → Fin Q → α)).map fun σ => (s, t, σ)

/-- **The replay test at position `p`.** On coins `s`, a tape `t` and a table `σ` of suffix tapes,
and with the answer `v` at position `p`: the run on the tape with the answers of `t` before `p`,
the answer `v` at `p` and the answers of `σ v` after `p` names `p` at a fresh query. -/
def replayBit {S P α β : Type*} [DecidableEq P] {Q : ℕ}
    (A : S → OracleComp P α (Option (Fin Q × β))) (p : Fin Q)
    (x : S × (Fin Q → α) × (α → Fin Q → α)) (v : α) : Bool :=
  namesFreshAt A x.1 (forkTape p x.2.1 (Function.update (x.2.2 v) p v)) p

/-- **The rerun's tape is uniform.** For a fixed position `p`, if `t` and `t'` are independent
uniform tapes, the tape `forkTape p t t'`, which agrees with `t` before `p` and with `t'` from `p`
on, is uniform. -/
theorem uniformOfFintype_bind_map_forkTape {Q : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (p : Fin Q) :
    ((uniformOfFintype (Fin Q → α)).bind fun t =>
        (uniformOfFintype (Fin Q → α)).map (forkTape p t)) =
      uniformOfFintype (Fin Q → α) := by
  let E : (Fin Q → α) × (Fin Q → α) ≃ (Fin Q → α) × (Fin Q → α) :=
    { toFun := fun q => (forkTape p q.1 q.2, forkTape p q.2 q.1)
      invFun := fun q => (forkTape p q.1 q.2, forkTape p q.2 q.1)
      left_inv := fun q => by
        obtain ⟨t, t'⟩ := q
        change (_, _) = (t, t')
        congr 1 <;> funext i <;> by_cases hi : i < p <;> simp [forkTape, hi]
      right_inv := fun q => by
        obtain ⟨t, t'⟩ := q
        change (_, _) = (t, t')
        congr 1 <;> funext i <;> by_cases hi : i < p <;> simp [forkTape, hi] }
  conv_rhs => rw [← PMF.map_id (uniformOfFintype (Fin Q → α))]
  rw [← uniformOfFintype_map_fst (β := (Fin Q → α)) (id : (Fin Q → α) → (Fin Q → α)),
    ← uniformOfFintype_map_equiv E, PMF.map_comp, uniformOfFintype_map_prod]
  rfl

namespace OracleComp

private theorem runLazyUntil_pure {P α β : Type*} [DecidableEq P] {Q : ℕ} (t : Fin Q → α)
    (p n : ℕ) (T : Table P α) (b : β) :
    runLazyUntil t p n T (.pure b) = (if n = p then some (T, .pure b) else none) := rfl

private theorem runLazyUntil_liftBind_of_eq {P α β : Type*} [DecidableEq P] {Q : ℕ}
    (t : Fin Q → α) (p : ℕ) {n : ℕ} (T : Table P α) (x : P) (k : α → OracleComp P α β)
    (hnp : n = p) :
    runLazyUntil t p n T (.liftBind x k) = some (T, .liftBind x k) := by
  simp only [runLazyUntil, hnp, ite_true]

private theorem runLazyUntil_liftBind_of_ne_of_some {P α β : Type*} [DecidableEq P] {Q : ℕ}
    (t : Fin Q → α) (p : ℕ) {n : ℕ} (T : Table P α) (x : P) (k : α → OracleComp P α β)
    {a : α} (hnp : n ≠ p) (hp : T x = some a) :
    runLazyUntil t p n T (.liftBind x k) = runLazyUntil t p (n + 1) T (k a) := by
  simp only [runLazyUntil, hnp, hp, ite_false]

private theorem runLazyUntil_liftBind_of_ne_of_none {P α β : Type*} [DecidableEq P] {Q : ℕ}
    (t : Fin Q → α) (p : ℕ) {n : ℕ} (T : Table P α) (x : P) (k : α → OracleComp P α β)
    (hnp : n ≠ p) (hp : T x = none) :
    runLazyUntil t p n T (.liftBind x k) =
      (if h : n < Q then
        runLazyUntil t p (n + 1) (fun x' => if x' = x then some (t ⟨n, h⟩) else T x')
          (k (t ⟨n, h⟩))
      else none) := by
  simp only [runLazyUntil, hnp, hp, ite_false]

private theorem runLazyUntil_liftBind_of_ne_of_none_of_lt {P α β : Type*} [DecidableEq P]
    {Q : ℕ} (t : Fin Q → α) (p : ℕ) {n : ℕ} (T : Table P α) (x : P)
    (k : α → OracleComp P α β) (hnp : n ≠ p) (hp : T x = none) (hnQ : n < Q) :
    runLazyUntil t p n T (.liftBind x k) = runLazyUntil t p (n + 1)
      (fun x' => if x' = x then some (t ⟨n, hnQ⟩) else T x') (k (t ⟨n, hnQ⟩)) := by
  rw [runLazyUntil_liftBind_of_ne_of_none _ _ _ _ _ hnp hp, dite_eq_left hnQ]

private theorem runLazyUntil_liftBind_of_ne_of_none_of_ge {P α β : Type*} [DecidableEq P]
    {Q : ℕ} (t : Fin Q → α) (p : ℕ) {n : ℕ} (T : Table P α) (x : P)
    (k : α → OracleComp P α β) (hnp : n ≠ p) (hp : T x = none) (hnQ : ¬n < Q) :
    runLazyUntil t p n T (.liftBind x k) = none := by
  rw [runLazyUntil_liftBind_of_ne_of_none _ _ _ _ _ hnp hp, dite_eq_right hnQ]

private theorem if_update_eq {P α : Type*} [DecidableEq P] (T : Table P α) (x : P) (a : α) :
    (fun x' => if x' = x then some a else T x') = Function.update T x (some a) := by
  funext x'
  by_cases hx : x' = x <;> simp [hx]

private theorem le_of_runLazyUntil_eq_some {P α β : Type*} [DecidableEq P] {Q : ℕ}
    (t : Fin Q → α) (p : ℕ) :
    ∀ (c : OracleComp P α β) (n : ℕ) (T : Table P α) (r : Table P α × OracleComp P α β),
      runLazyUntil t p n T c = some r → n ≤ p := by
  intro c
  induction c with
  | pure _ =>
    intro n _ _ h
    rw [runLazyUntil_pure] at h
    split at h
    · omega
    · simp at h
  | liftBind x k ih =>
    intro n T _ h
    by_cases hnp : n = p
    · omega
    · cases hTx : T x with
      | some a =>
        rw [runLazyUntil_liftBind_of_ne_of_some _ _ _ _ _ hnp hTx] at h
        have := ih a (n + 1) T _ h
        omega
      | none =>
        by_cases hnQ : n < Q
        · rw [runLazyUntil_liftBind_of_ne_of_none_of_lt _ _ _ _ _ hnp hTx hnQ] at h
          have := ih _ (n + 1) _ _ h
          omega
        · rw [runLazyUntil_liftBind_of_ne_of_none_of_ge _ _ _ _ _ hnp hTx hnQ] at h
          simp at h

/-- **Marginal of the rerun.** For a fixed position `p` and independent uniform tapes `t` and
`t'`, the run against the lazy table on the rerun's tape `forkTape p t t'`, from counter `n` with
the table `T` and default output `d`, has the output distribution of the run on `t`. -/
theorem map_runLazy_forkTape {P α β : Type*} [DecidableEq P] [Fintype α] [Nonempty α] {Q : ℕ}
    (p : Fin Q) (d : β) (n : ℕ) (T : Table P α) (c : OracleComp P α β) :
    ((uniformOfFintype (Fin Q → α)).bind fun t =>
        (uniformOfFintype (Fin Q → α)).map fun t' => runLazy (forkTape p t t') d n T c) =
      (uniformOfFintype (Fin Q → α)).map fun t => runLazy t d n T c := by
  have h : ∀ t : Fin Q → α,
      (uniformOfFintype (Fin Q → α)).map (fun t' => runLazy (forkTape p t t') d n T c) =
        ((uniformOfFintype (Fin Q → α)).map (forkTape p t)).map
          fun τ => runLazy τ d n T c :=
    fun t => (PMF.map_comp (forkTape p t) _ (fun τ => runLazy τ d n T c)).symm
  simp only [h, ← PMF.map_bind, uniformOfFintype_bind_map_forkTape]

/-- **Both runs are runs against the lazy random oracle.** Let `c` make at most `q` queries along
every path and let `n + q ≤ Q`. For a fixed position `p`, the run on the rerun's tape
`forkTape p t t'` (independent uniform tapes `t` and `t'`), from counter `n` with the table `T`,
has the output distribution of `c` run against the lazy random function from `T`, as the run on
`t` has (`OracleComp.map_runLazy`). -/
theorem map_runLazy_forkTape_eq_lazyRF_of_isQueryBounded_of_add_le {P α β : Type*}
    [DecidableEq P] [Fintype α] [Nonempty α]
    {Q q : ℕ} (p : Fin Q) (d : β) (n : ℕ) (T : Table P α) {c : OracleComp P α β}
    (hc : FreeM.IsQueryBounded q c) (hn : n + q ≤ Q) :
    ((uniformOfFintype (Fin Q → α)).bind fun t =>
        (uniformOfFintype (Fin Q → α)).map fun t' => runLazy (forkTape p t t') d n T c) =
      (lazyRF c T).map Prod.fst := by
  rw [map_runLazy_forkTape, map_runLazy d c n T hc hn]

/-- **The state at counter `p` depends only on the answers before `p`.** If two tapes agree at
every position below `p`, then from every counter `n ≤ p` and table `T` the runs against the lazy
tables with these tapes reach counter `p` in the same state, or both stop before. -/
theorem runLazyUntil_congr {P α β : Type*} [DecidableEq P] {Q : ℕ} {t t' : Fin Q → α} {p : ℕ}
    (h : ∀ i : Fin Q, (i : ℕ) < p → t i = t' i) :
    ∀ (c : OracleComp P α β) (n : ℕ) (T : Table P α), n ≤ p →
      runLazyUntil t p n T c = runLazyUntil t' p n T c := by
  intro c
  induction c with
  | pure _ =>
    intro n T _
    simp only [runLazyUntil_pure]
  | liftBind x k ih =>
    intro n T hn
    by_cases hnp : n = p
    · rw [runLazyUntil_liftBind_of_eq _ _ _ _ _ hnp,
        runLazyUntil_liftBind_of_eq _ _ _ _ _ hnp]
    · cases hTx : T x with
      | some a =>
        rw [runLazyUntil_liftBind_of_ne_of_some _ _ _ _ _ hnp hTx,
          runLazyUntil_liftBind_of_ne_of_some _ _ _ _ _ hnp hTx]
        exact ih _ _ _ (by omega)
      | none =>
        by_cases hnQ : n < Q
        · rw [runLazyUntil_liftBind_of_ne_of_none_of_lt _ _ _ _ _ hnp hTx hnQ,
            runLazyUntil_liftBind_of_ne_of_none_of_lt _ _ _ _ _ hnp hTx hnQ]
          have hlt : n < p := by omega
          have hteq : t ⟨n, hnQ⟩ = t' ⟨n, hnQ⟩ := h ⟨n, hnQ⟩ hlt
          rw [hteq]
          exact ih _ _ _ (by omega)
        · rw [runLazyUntil_liftBind_of_ne_of_none_of_ge _ _ _ _ _ hnp hTx hnQ,
            runLazyUntil_liftBind_of_ne_of_none_of_ge _ _ _ _ _ hnp hTx hnQ]

/-- **The forked query is the original's.** For a counter `n ≤ p`, the fresh query asked at
counter `p`, if any, is the same in the run on the rerun's tape `forkTape p t t'` as in the run
on `t` (both sides are `Option` values and may both be `none`). -/
theorem freshQueryAt_forkTape {P α β : Type*} [DecidableEq P] {Q : ℕ} (p : Fin Q)
    (t t' : Fin Q → α) {n : ℕ} (hn : n ≤ p) (T : Table P α) (c : OracleComp P α β) :
    freshQueryAt (forkTape p t t') p n T c = freshQueryAt t p n T c := by
  have hfork : ∀ i : Fin Q, (i : ℕ) < p → forkTape p t t' i = t i := by
    intro i hi
    have hi' : i < p := Fin.lt_def.mpr hi
    simp [forkTape, hi']
  unfold freshQueryAt
  rw [runLazyUntil_congr hfork c n T hn]

/-- **A run resumes from its state at counter `p`.** If the run of `c` from counter `n` with the
table `T` reaches counter `p` with the table `T'` and the rest `c'` of the computation, then it has
the result of running `c'` from counter `p` with the table `T'`. -/
theorem runLazy_eq_of_runLazyUntil {P α β : Type*} [DecidableEq P] {Q : ℕ} (t : Fin Q → α)
    (d : β) {p : ℕ} :
    ∀ {c : OracleComp P α β} {n : ℕ} {T T' : Table P α} {c' : OracleComp P α β},
      runLazyUntil t p n T c = some (T', c') → runLazy t d n T c = runLazy t d p T' c' := by
  intro c
  induction c with
  | pure _ =>
    intro n T T' c' h
    rw [runLazyUntil_pure] at h
    split at h
    · cases h
      have hnp : n = p := by omega
      subst hnp
      rfl
    · simp at h
  | liftBind x k ih =>
    intro n T T' c' h
    by_cases hnp : n = p
    · subst hnp
      rw [runLazyUntil_liftBind_of_eq _ _ _ _ _ rfl] at h
      cases h
      rfl
    · cases hTx : T x with
      | some a =>
        rw [runLazyUntil_liftBind_of_ne_of_some _ _ _ _ _ hnp hTx] at h
        rw [runLazy_liftBind_of_some _ _ _ _ hTx]
        exact ih _ h
      | none =>
        by_cases hnQ : n < Q
        · rw [runLazyUntil_liftBind_of_ne_of_none_of_lt _ _ _ _ _ hnp hTx hnQ] at h
          rw [if_update_eq] at h
          rw [runLazy_liftBind_of_none _ _ hnQ _ hTx]
          exact ih _ h
        · rw [runLazyUntil_liftBind_of_ne_of_none_of_ge _ _ _ _ _ hnp hTx hnQ] at h
          simp at h

/-- **The query-index lemma: the two runs agree until the forked query.** Suppose the run of `c`
on the tape `t`, from counter `n` with the table `T`, reaches counter `p` with the table `T'` and
asks there a query `x` that `T'` does not record. Then the run on `t` and the run on the rerun's
tape `forkTape p t t'` both pass through this state: they answer `x` with `t p` and with `t' p`,
record the answer, and continue from counter `p + 1` on the tapes `t` and `t'`. -/
theorem runLazy_forkTape_of_runLazyUntil_of_lookup_eq_none {P α β : Type*} [DecidableEq P]
    {Q : ℕ} {p : Fin Q}
    {t : Fin Q → α} (t' : Fin Q → α) (d : β) {n : ℕ} {T T' : Table P α}
    {c : OracleComp P α β} {x : P} {k : α → OracleComp P α β}
    (hcut : runLazyUntil t p n T c = some (T', .liftBind x k)) (hx : T' x = none) :
    runLazy t d n T c = runLazy t d (p + 1) (Function.update T' x (some (t p))) (k (t p)) ∧
      runLazy (forkTape p t t') d n T c =
        runLazy t' d (p + 1) (Function.update T' x (some (t' p))) (k (t' p)) := by
  have hnp : n ≤ (p : ℕ) := le_of_runLazyUntil_eq_some t _ c n T _ hcut
  have hfork : ∀ i : Fin Q, (i : ℕ) < (p : ℕ) → forkTape p t t' i = t i := by
    intro i hi
    have hi' : i < p := Fin.lt_def.mpr hi
    simp [forkTape, hi']
  have hcut' : runLazyUntil (forkTape p t t') (p : ℕ) n T c = some (T', .liftBind x k) := by
    rw [runLazyUntil_congr hfork c n T hnp]
    exact hcut
  constructor
  · rw [runLazy_eq_of_runLazyUntil t d hcut, runLazy_liftBind_of_none t d p.isLt k hx]
  · rw [runLazy_eq_of_runLazyUntil _ d hcut', runLazy_liftBind_of_none _ d p.isLt k hx]
    have hft : (forkTape p t t') ⟨(p : ℕ), p.isLt⟩ = t' p := by
      change (forkTape p t t') p = t' p
      simp [forkTape]
    rw [hft]
    exact runLazy_congr d (fun c (hc : ((p : ℕ) + 1 : ℕ) ≤ (c : ℕ)) => by
      have hnc : ¬(c : ℕ) < (p : ℕ) := by omega
      simp [forkTape, Fin.lt_def, hnc]) _ _ _ le_rfl

end OracleComp

/-- **A successful fork comes from two runs that share their past.** If the forking algorithm
returns `some (p, y, y')`, there are coins `s` in the support of `X` and tapes `t` and `t'` with
`t p ≠ t' p` such that the run of `A` on `t` outputs `(p, y)`, the run on `forkTape p t t'` outputs
`(p, y')`, and both runs ask the same fresh query `x` at counter `p`. -/
theorem exists_of_mem_support_fork {S P α β : Type*} [DecidableEq P] [Fintype α] [Nonempty α]
    [DecidableEq α] {Q : ℕ} {X : PMF S} {A : S → OracleComp P α (Option (Fin Q × β))}
    {p : Fin Q} {y y' : β} (h : some (p, y, y') ∈ (fork X A).support) :
    ∃ s ∈ X.support, ∃ t t' : Fin Q → α, ∃ x : P, t p ≠ t' p ∧
      OracleComp.runLazy t none 0 Table.empty (A s) = some (p, y) ∧
      OracleComp.runLazy (forkTape p t t') none 0 Table.empty (A s) = some (p, y') ∧
      OracleComp.freshQueryAt t p 0 Table.empty (A s) = some x ∧
      OracleComp.freshQueryAt (forkTape p t t') p 0 Table.empty (A s) = some x := by
  simp only [fork, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
  obtain ⟨s, hs, t, -, t', -, hfw⟩ := h
  simp only [forkWith] at hfw
  cases h1 : OracleComp.runLazy t none 0 Table.empty (A s) with
  | none =>
    simp [h1] at hfw
  | some v =>
    obtain ⟨p₀, y₀⟩ := v
    simp only [h1] at hfw
    cases h2 : OracleComp.runLazy (forkTape p₀ t t') none 0 Table.empty (A s) with
    | none =>
      simp [h2] at hfw
    | some v' =>
      obtain ⟨p', y₁⟩ := v'
      simp only [h2] at hfw
      by_cases hC : ((OracleComp.freshQueryAt t p₀ 0 Table.empty (A s)).isSome ∧ p' = p₀ ∧
        t p₀ ≠ t' p₀)
      · rw [ite_eq_left hC] at hfw
        simp only [Option.some.injEq, Prod.mk.injEq] at hfw
        obtain ⟨hp₀, hy₀, hy₁⟩ := hfw
        have e1 : p = p₀ := hp₀.symm
        have e2 : y = y₀ := hy₀.symm
        have e3 : y' = y₁ := hy₁.symm
        subst e1
        subst e2
        subst e3
        obtain ⟨hx, hpp, hne⟩ := hC
        obtain ⟨x, hfx⟩ := Option.isSome_iff_exists.mp hx
        refine ⟨s, hs, t, t', x, hne, h1, ?_, hfx, ?_⟩
        · rw [hpp] at h2
          exact h2
        · rw [OracleComp.freshQueryAt_forkTape p t t' (Nat.zero_le _) _ _]
          exact hfx
      · simp [hC] at hfw

private theorem forkTape_apply_of_lt {Q : ℕ} {α : Type*} (p : Fin Q) (t t' : Fin Q → α)
    {i : Fin Q} (hi : i < p) : forkTape p t t' i = t i := by
  simp [forkTape, hi]

private theorem forkTape_apply_of_ge {Q : ℕ} {α : Type*} (p : Fin Q) (t t' : Fin Q → α)
    {i : Fin Q} (hi : ¬i < p) : forkTape p t t' i = t' i := by
  simp [forkTape, hi]

private theorem forkTape_self {Q : ℕ} {α : Type*} (p : Fin Q) (t : Fin Q → α) :
    forkTape p t t = t := by
  funext i
  by_cases hi : i < p <;> simp [forkTape, hi]

private theorem forkTape_congr {Q : ℕ} {α : Type*} {p : Fin Q} {t₁ t₂ τ₁ τ₂ : Fin Q → α}
    (hpre : ∀ i : Fin Q, i < p → t₁ i = t₂ i)
    (hsuf : ∀ i : Fin Q, ¬i < p → τ₁ i = τ₂ i) :
    forkTape p t₁ τ₁ = forkTape p t₂ τ₂ := by
  funext i
  by_cases hi : i < p
  · rw [forkTape_apply_of_lt _ _ _ hi, forkTape_apply_of_lt _ _ _ hi, hpre i hi]
  · rw [forkTape_apply_of_ge _ _ _ hi, forkTape_apply_of_ge _ _ _ hi, hsuf i hi]

private theorem forkTape_update_left {Q : ℕ} {α : Type*} (p : Fin Q) (t : Fin Q → α)
    (b v : α) :
    forkTape p (Function.update t p b) (Function.update (Function.update t p b) p v) =
      forkTape p t (Function.update t p v) := by
  apply forkTape_congr
  · intro i hi
    exact Function.update_of_ne (ne_of_lt hi) _ _
  · intro i hi
    by_cases hip : i = p
    · subst hip
      simp [Function.update_self]
    · simp [Function.update_of_ne hip]

private theorem forkTape_forkTape_update {Q : ℕ} {α : Type*} (p : Fin Q) (t τ : Fin Q → α)
    (v : α) :
    forkTape p (forkTape p t τ) (Function.update (forkTape p t τ) p v) =
      forkTape p t (Function.update τ p v) := by
  apply forkTape_congr
  · intro i hi
    exact forkTape_apply_of_lt _ _ _ hi
  · intro i hi
    by_cases hip : i = p
    · subst hip
      simp [Function.update_self]
    · rw [Function.update_of_ne hip, Function.update_of_ne hip,
        forkTape_apply_of_ge _ _ _ hi]

private theorem forkTape_forkTape_left {Q : ℕ} {α : Type*} (p : Fin Q) (t τ σ : Fin Q → α) :
    forkTape p (forkTape p t τ) σ = forkTape p t σ :=
  forkTape_congr (fun _ hi => forkTape_apply_of_lt _ _ _ hi) (fun _ _ => rfl)

private theorem forkTape_update_prefix {Q : ℕ} {α : Type*} (p : Fin Q) (t σ : Fin Q → α)
    (b : α) : forkTape p (Function.update t p b) σ = forkTape p t σ :=
  forkTape_congr (fun _ hi => Function.update_of_ne (ne_of_lt hi) _ _) (fun _ _ => rfl)

private theorem bind_map_comm {α β γ : Type*} (p : PMF α) (q : PMF β) (f : α → β → γ) :
    (p.bind fun a => q.map (f a)) = (q.bind fun b => p.map fun a => f a b) := by
  calc (p.bind fun a => q.map (f a))
      = (p.bind fun a => q.bind fun b => PMF.pure (f a b)) := rfl
    _ = (q.bind fun b => p.bind fun a => PMF.pure (f a b)) := PMF.bind_comm p q _
    _ = (q.bind fun b => p.map fun a => f a b) := rfl

private theorem bind_map_update_table {Q : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] (v : α) (F : (α → Fin Q → α) → Bool) :
    ((uniformOfFintype (Fin Q → α)).bind fun τ =>
        (uniformOfFintype (α → Fin Q → α)).map fun σ => F (Function.update σ v τ)) =
      (uniformOfFintype (α → Fin Q → α)).map F := by
  let e : (Fin Q → α) × (α → Fin Q → α) ≃ (α → Fin Q → α) × (Fin Q → α) :=
    { toFun := fun q => (Function.update q.2 v q.1, q.2 v)
      invFun := fun q => (q.1 v, Function.update q.1 v q.2)
      left_inv := fun q => by
        obtain ⟨τ, σ⟩ := q
        change (_, _) = (τ, σ)
        congr 1
        · exact Function.update_self _ _ _
        · rw [Function.update_idem, Function.update_eq_self]
      right_inv := fun q => by
        obtain ⟨σ, τ⟩ := q
        change (_, _) = (σ, τ)
        congr 1
        · rw [Function.update_idem, Function.update_eq_self]
        · exact Function.update_self _ _ _ }
  rw [← uniformOfFintype_map_fst (β := (Fin Q → α)) F, ← uniformOfFintype_map_equiv e,
    PMF.map_comp, uniformOfFintype_map_prod]
  rfl

private theorem map_eval_uniform {Q : ℕ} {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (v : α) (G : (Fin Q → α) → Bool) :
    (uniformOfFintype (α → Fin Q → α)).map (fun σ => G (σ v)) =
      (uniformOfFintype (Fin Q → α)).map G := by
  have h := bind_map_update_table (Q := Q) (α := α) v (fun σ => G (σ v))
  have e : ∀ τ : Fin Q → α, (uniformOfFintype (α → Fin Q → α)).map
      (fun σ => G ((Function.update σ v τ) v)) = PMF.pure (G τ) := by
    intro τ
    have hτ : (fun σ : α → Fin Q → α => G ((Function.update σ v τ) v)) = fun _ => G τ := by
      funext σ
      rw [Function.update_self]
    rw [hτ]
    exact PMF.map_const _ _
  calc (uniformOfFintype (α → Fin Q → α)).map (fun σ => G (σ v))
      = (uniformOfFintype (Fin Q → α)).bind fun τ =>
          (uniformOfFintype (α → Fin Q → α)).map fun σ => G ((Function.update σ v τ) v) :=
        h.symm
    _ = (uniformOfFintype (Fin Q → α)).map G := by
        simp only [e]
        exact PMF.bind_pure_comp _ _

private theorem map_eval_pair_uniform {Q : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] (a a' : α) (hne : a ≠ a')
    (L : (Fin Q → α) → (Fin Q → α) → Bool) :
    (uniformOfFintype (α → Fin Q → α)).map (fun σ => L (σ a) (σ a')) =
      (uniformOfFintype (Fin Q → α)).bind fun τ =>
        (uniformOfFintype (Fin Q → α)).map fun τ' => L τ τ' := by
  have h := bind_map_update_table (Q := Q) (α := α) a (fun σ => L (σ a) (σ a'))
  have e1 : ∀ τ : Fin Q → α, (fun σ : α → Fin Q → α => L ((Function.update σ a τ) a)
      ((Function.update σ a τ) a')) = (fun σ => L τ (σ a')) := by
    intro τ
    funext σ
    rw [Function.update_self, Function.update_of_ne (Ne.symm hne)]
  calc (uniformOfFintype (α → Fin Q → α)).map (fun σ => L (σ a) (σ a'))
      = (uniformOfFintype (Fin Q → α)).bind fun τ =>
          (uniformOfFintype (α → Fin Q → α)).map fun σ => L ((Function.update σ a τ) a)
            ((Function.update σ a τ) a') := h.symm
    _ = (uniformOfFintype (Fin Q → α)).bind fun τ =>
          (uniformOfFintype (Fin Q → α)).map fun τ' => L τ τ' := by
        congr 1
        funext τ
        rw [e1]
        exact map_eval_uniform a' _

private theorem forkWith_bit_eq {S P α β : Type*} [DecidableEq P] [DecidableEq α] {Q : ℕ}
    (A : S → OracleComp P α (Option (Fin Q × β))) (s : S) (t t' : Fin Q → α) (p : Fin Q) :
    decide ((forkWith A s t t').map Prod.fst = some p) =
      (namesFreshAt A s t p && namesFreshAt A s (forkTape p t t') p &&
        decide (t p ≠ t' p)) := by
  have efalse : ∀ q : Fin Q,
      decide ((none : Option (Fin Q × β)).map Prod.fst = some q) = false := by
    intro q
    simp
  have etrue : ∀ (q : Fin Q) (y : β),
      decide ((some (q, y) : Option (Fin Q × β)).map Prod.fst = some q) = true := by
    intro q y
    simp
  have eneq : ∀ (p₀ p : Fin Q) (y : β), p₀ ≠ p →
      decide ((some (p₀, y) : Option (Fin Q × β)).map Prod.fst = some p) = false := by
    intro p₀ p y h
    simp [h]
  have efalse3 : ∀ q : Fin Q,
      decide ((none : Option (Fin Q × β × β)).map Prod.fst = some q) = false := by
    intro q
    simp
  have etrue3 : ∀ (p : Fin Q) (y₀ y₁ : β),
      decide ((some (p, y₀, y₁) : Option (Fin Q × β × β)).map Prod.fst = some p) =
        true := by
    intro p y₀ y₁
    simp
  have eneq3 : ∀ (p₀ p : Fin Q) (y₀ y₁ : β), p₀ ≠ p →
      decide ((some (p₀, y₀, y₁) : Option (Fin Q × β × β)).map Prod.fst = some p) =
        false := by
    intro p₀ p y₀ y₁ h
    simp [h]
  have dtrue : ∀ (a a' : α), a ≠ a' → decide (a ≠ a') = true := fun a a' h => by
    simp [h]
  have dfalse : ∀ (a a' : α), ¬a ≠ a' → decide (a ≠ a') = false := fun a a' h => by
    simp [h]
  have dFalse : decide False = false := by simp
  simp only [forkWith, namesFreshAt]
  by_cases h1 : OracleComp.runLazy t none 0 Table.empty (A s) = none
  · simp only [h1, efalse, efalse3, Bool.false_and]
  · obtain ⟨v, h1v⟩ := Option.ne_none_iff_exists'.mp h1
    obtain ⟨p₀, y₀⟩ := v
    simp only [h1v]
    by_cases h2 : OracleComp.runLazy (forkTape p₀ t t') none 0 Table.empty (A s) = none
    · by_cases hp₀ : p₀ = p
      · subst hp₀
        simp only [h2, efalse, efalse3, Bool.false_and, Bool.and_false]
      · simp only [h2, efalse3, eneq p₀ p y₀ hp₀, Bool.false_and]
    · obtain ⟨v', h2v⟩ := Option.ne_none_iff_exists'.mp h2
      obtain ⟨p', y₁⟩ := v'
      simp only [h2v]
      by_cases hC : ((OracleComp.freshQueryAt t p₀ 0 Table.empty (A s)).isSome ∧ p' = p₀ ∧
        t p₀ ≠ t' p₀)
      · rw [ite_eq_left hC]
        by_cases hp₀ : p₀ = p
        · subst hp₀
          obtain ⟨hf, hpp, hne⟩ := hC
          have hf' : (OracleComp.freshQueryAt t p₀ 0 Table.empty (A s)).isSome = true := hf
          have fq := OracleComp.freshQueryAt_forkTape p₀ t t' (Nat.zero_le _)
            Table.empty (A s)
          simp only [h2v, etrue3 p₀ y₀ y₁, etrue p₀ y₀, etrue p₀ y₁, fq, hf', hpp,
            dtrue _ _ hne, Bool.and_true]
        · simp only [eneq3 p₀ p y₀ y₁ hp₀, eneq p₀ p y₀ hp₀, Bool.false_and]
      · rw [ite_eq_right hC]
        by_cases hp₀ : p₀ = p
        · subst hp₀
          have fq := OracleComp.freshQueryAt_forkTape p₀ t t' (Nat.zero_le _)
            Table.empty (A s)
          rw [fq]
          cases hf' : (OracleComp.freshQueryAt t p₀ 0 Table.empty (A s)).isSome
          · simp only [efalse3, Bool.false_and, Bool.and_false]
          · by_cases he : p' = p₀
            · by_cases hn : t p₀ ≠ t' p₀
              · exact absurd ⟨hf', he, hn⟩ hC
              · simp only [efalse3, dfalse _ _ hn, Bool.and_false]
            · simp only [h2v, efalse3, Option.map_some, Option.some.injEq, he, dFalse,
                Bool.false_and, Bool.and_false]
        · simp only [efalse3, eneq p₀ p y₀ hp₀, Bool.false_and]

/-- **A run names position `p`, in rewinding form.** The probability that a run of `A` (coins from
`X`, uniform tape) names `p` at a fresh query is the probability that `replayBit A p x v` holds for
`x` drawn from `replayInput X` and an independent uniform answer `v`. -/
theorem winProb_namesFreshAt_eq {S P α β : Type*} [DecidableEq P] [Fintype α] [Nonempty α]
    [DecidableEq α] {Q : ℕ} (X : PMF S) (A : S → OracleComp P α (Option (Fin Q × β)))
    (p : Fin Q) :
    winProb (X.bind fun s => (uniformOfFintype (Fin Q → α)).map fun t => namesFreshAt A s t p) =
      winProb ((replayInput X).bind fun x => (uniformOfFintype α).map (replayBit A p x)) := by
  have s1 : ∀ s : S, (uniformOfFintype (Fin Q → α)).map
      (fun t => namesFreshAt A s t p) =
      (uniformOfFintype α).bind fun v => (uniformOfFintype (Fin Q → α)).map fun t =>
        namesFreshAt A s (forkTape p t (Function.update t p v)) p := by
    intro s
    have hA := uniformOfFintype_map_apply_eq_bind (Q := Q) (α := α) (γ := Bool) p
      (fun v t => namesFreshAt A s (forkTape p t (Function.update t p v)) p)
      (fun v t b => by simp only [forkTape_update_left])
    have e0 : (fun t : Fin Q → α =>
        namesFreshAt A s (forkTape p t (Function.update t p (t p))) p) =
        (fun t => namesFreshAt A s t p) := by
      funext t
      rw [Function.update_eq_self, forkTape_self]
    rw [← e0]
    exact hA
  have s2 : ∀ s : S, ∀ v : α, (uniformOfFintype (Fin Q → α)).map
      (fun t => namesFreshAt A s (forkTape p t (Function.update t p v)) p) =
      (uniformOfFintype (Fin Q → α)).bind fun t => (uniformOfFintype (Fin Q → α)).map
        fun τ => namesFreshAt A s (forkTape p t (Function.update τ p v)) p := by
    intro s v
    have m1 := uniformOfFintype_bind_map_forkTape (Q := Q) (α := α) p
    have e2 : ∀ t τ : Fin Q → α, namesFreshAt A s
        (forkTape p (forkTape p t τ) (Function.update (forkTape p t τ) p v)) p =
        namesFreshAt A s (forkTape p t (Function.update τ p v)) p := fun t τ => by
      rw [forkTape_forkTape_update]
    calc (uniformOfFintype (Fin Q → α)).map
            (fun t => namesFreshAt A s (forkTape p t (Function.update t p v)) p)
        = ((uniformOfFintype (Fin Q → α)).bind fun t =>
            (uniformOfFintype (Fin Q → α)).map (forkTape p t)).map
            (fun w => namesFreshAt A s (forkTape p w (Function.update w p v)) p) := by
          rw [m1]
      _ = (uniformOfFintype (Fin Q → α)).bind fun t =>
            (uniformOfFintype (Fin Q → α)).map fun τ =>
              namesFreshAt A s (forkTape p t (Function.update τ p v)) p := by
          rw [PMF.map_bind]
          congr 1
          funext t
          rw [PMF.map_comp]
          congr 1
          funext τ
          exact e2 t τ
  have comm3a : ∀ s : S, ((uniformOfFintype α).bind fun v =>
      (uniformOfFintype (Fin Q → α)).bind fun t => (uniformOfFintype (Fin Q → α)).map
        fun τ => namesFreshAt A s (forkTape p t (Function.update τ p v)) p) =
      ((uniformOfFintype (Fin Q → α)).bind fun t => (uniformOfFintype α).bind fun v =>
        (uniformOfFintype (Fin Q → α)).map fun τ =>
          namesFreshAt A s (forkTape p t (Function.update τ p v)) p) := fun s =>
    PMF.bind_comm _ _ _
  have per_t : ∀ s : S, ∀ t : Fin Q → α, ((uniformOfFintype α).bind fun v =>
      (uniformOfFintype (Fin Q → α)).map fun τ =>
        namesFreshAt A s (forkTape p t (Function.update τ p v)) p) =
      ((uniformOfFintype (α → Fin Q → α)).bind fun σ => (uniformOfFintype α).map fun v =>
        namesFreshAt A s (forkTape p t (Function.update (σ v) p v)) p) := by
    intro s t
    have e : ∀ v : α, (uniformOfFintype (Fin Q → α)).map
        (fun τ => namesFreshAt A s (forkTape p t (Function.update τ p v)) p) =
        (uniformOfFintype (α → Fin Q → α)).map fun σ =>
          namesFreshAt A s (forkTape p t (Function.update (σ v) p v)) p := fun v =>
      (map_eval_uniform v _).symm
    simp only [e]
    exact bind_map_comm _ _ _
  have per_s : ∀ s : S, (uniformOfFintype (Fin Q → α)).map
      (fun t => namesFreshAt A s t p) =
      (uniformOfFintype (Fin Q → α)).bind fun t =>
        (uniformOfFintype (α → Fin Q → α)).bind fun σ => (uniformOfFintype α).map fun v =>
          namesFreshAt A s (forkTape p t (Function.update (σ v) p v)) p := by
    intro s
    rw [s1 s]
    simp only [s2 s]
    rw [comm3a s]
    simp only [per_t s]
  have rhs_eq : ((replayInput X).bind fun x =>
      (uniformOfFintype α).map (replayBit A p x)) =
      (X.bind fun s => (uniformOfFintype (Fin Q → α)).bind fun t =>
        (uniformOfFintype (α → Fin Q → α)).bind fun σ => (uniformOfFintype α).map fun v =>
          namesFreshAt A s (forkTape p t (Function.update (σ v) p v)) p) := by
    unfold replayInput
    rw [PMF.bind_bind]
    congr 1
    funext s
    rw [PMF.bind_bind]
    congr 1
    funext t
    rw [PMF.bind_map]
    congr 1
  congr 1
  simp only [per_s]
  exact rhs_eq.symm

/-- **The fork succeeds at position `p`, in rewinding form.** The probability that the forking
algorithm succeeds with position `p` is the probability that `replayBit A p x v` and
`replayBit A p x v'` both hold and `v ≠ v'`, for `x` drawn from `replayInput X` and independent
uniform answers `v` and `v'`. With `winProb_namesFreshAt_eq`, these are the two sides of the
rewinding lemma for the distribution `replayInput X` and the tests `replayBit A p`. -/
theorem winProb_fork_eq {S P α β : Type*} [DecidableEq P] [Fintype α] [Nonempty α]
    [DecidableEq α] {Q : ℕ} (X : PMF S) (A : S → OracleComp P α (Option (Fin Q × β)))
    (p : Fin Q) :
    winProb ((fork X A).map fun r => decide (r.map Prod.fst = some p)) =
      winProb ((replayInput X).bind fun x => (uniformOfFintype α).bind fun v =>
        (uniformOfFintype α).map fun v' =>
          replayBit A p x v && replayBit A p x v' && decide (v ≠ v')) := by
  have a_step : ∀ s : S, ∀ t : Fin Q → α,
      (uniformOfFintype (Fin Q → α)).map (fun t' =>
        namesFreshAt A s t p && namesFreshAt A s (forkTape p t t') p &&
          decide (t p ≠ t' p)) =
      (uniformOfFintype α).bind fun a' => (uniformOfFintype (Fin Q → α)).map fun t' =>
        namesFreshAt A s t p &&
          namesFreshAt A s (forkTape p t (Function.update t' p a')) p &&
          decide (t p ≠ a') := by
    intro s t
    have hA := uniformOfFintype_map_apply_eq_bind (Q := Q) (α := α) (γ := Bool) p
      (fun a' t' => namesFreshAt A s t p &&
        namesFreshAt A s (forkTape p t (Function.update t' p a')) p && decide (t p ≠ a'))
      (fun a' t' b => by simp only [Function.update_idem])
    have e_a0 : (fun t' : Fin Q → α => namesFreshAt A s t p &&
        namesFreshAt A s (forkTape p t (Function.update t' p (t' p))) p &&
          decide (t p ≠ t' p)) =
        (fun t' => namesFreshAt A s t p && namesFreshAt A s (forkTape p t t') p &&
          decide (t p ≠ t' p)) := by
      funext t'
      rw [Function.update_eq_self]
    rw [← e_a0]
    exact hA
  have b_pair : ∀ s : S, ∀ t : Fin Q → α,
      ((uniformOfFintype α).bind fun a' => (uniformOfFintype (Fin Q → α)).map fun t' =>
        namesFreshAt A s t p &&
          namesFreshAt A s (forkTape p t (Function.update t' p a')) p &&
          decide (t p ≠ a')) =
      (uniformOfFintype (α × (Fin Q → α))).map fun q =>
        namesFreshAt A s t p &&
          namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
          decide (t p ≠ q.1) := fun s t =>
    (uniformOfFintype_map_prod (fun q : α × (Fin Q → α) =>
      namesFreshAt A s t p &&
        namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
        decide (t p ≠ q.1))).symm
  have b_comm : ∀ s : S, ((uniformOfFintype (Fin Q → α)).bind fun t =>
      (uniformOfFintype (α × (Fin Q → α))).map fun q =>
        namesFreshAt A s t p &&
          namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
          decide (t p ≠ q.1)) =
      ((uniformOfFintype (α × (Fin Q → α))).bind fun q =>
        (uniformOfFintype (Fin Q → α)).map fun t =>
          namesFreshAt A s t p &&
            namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
            decide (t p ≠ q.1)) := fun s => bind_map_comm _ _ _
  have b_apply : ∀ s : S, ∀ q : α × (Fin Q → α),
      (uniformOfFintype (Fin Q → α)).map (fun t =>
        namesFreshAt A s t p &&
          namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
          decide (t p ≠ q.1)) =
      (uniformOfFintype α).bind fun a => (uniformOfFintype (Fin Q → α)).map fun t =>
        namesFreshAt A s (forkTape p t (Function.update t p a)) p &&
          namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
          decide (a ≠ q.1) := by
    intro s q
    have hB := uniformOfFintype_map_apply_eq_bind (Q := Q) (α := α) (γ := Bool) p
      (fun a t => namesFreshAt A s (forkTape p t (Function.update t p a)) p &&
        namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p && decide (a ≠ q.1))
      (fun a t b => by
        simp only [forkTape_update_left]
        simp only [forkTape_update_prefix])
    have e_b0 : (fun t : Fin Q → α =>
        namesFreshAt A s (forkTape p t (Function.update t p (t p))) p &&
          namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
          decide (t p ≠ q.1)) =
        (fun t => namesFreshAt A s t p &&
          namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
          decide (t p ≠ q.1)) := by
      funext t
      rw [Function.update_eq_self, forkTape_self]
    rw [← e_b0]
    exact hB
  have b_uncomm1 : ∀ s : S, ((uniformOfFintype (α × (Fin Q → α))).bind fun q =>
      (uniformOfFintype α).bind fun a => (uniformOfFintype (Fin Q → α)).map fun t =>
        namesFreshAt A s (forkTape p t (Function.update t p a)) p &&
          namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
          decide (a ≠ q.1)) =
      ((uniformOfFintype α).bind fun a =>
        (uniformOfFintype (α × (Fin Q → α))).bind fun q =>
          (uniformOfFintype (Fin Q → α)).map fun t =>
            namesFreshAt A s (forkTape p t (Function.update t p a)) p &&
              namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
              decide (a ≠ q.1)) := fun s => PMF.bind_comm _ _ _
  have b_uncomm2 : ∀ s : S, ∀ a : α, ((uniformOfFintype (α × (Fin Q → α))).bind fun q =>
      (uniformOfFintype (Fin Q → α)).map fun t =>
        namesFreshAt A s (forkTape p t (Function.update t p a)) p &&
          namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
          decide (a ≠ q.1)) =
      ((uniformOfFintype (Fin Q → α)).bind fun t =>
        (uniformOfFintype (α × (Fin Q → α))).map fun q =>
          namesFreshAt A s (forkTape p t (Function.update t p a)) p &&
            namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
            decide (a ≠ q.1)) := fun s a => bind_map_comm _ _ _
  have b_frompair : ∀ s : S, ∀ a : α, ∀ t : Fin Q → α,
      (uniformOfFintype (α × (Fin Q → α))).map (fun q =>
        namesFreshAt A s (forkTape p t (Function.update t p a)) p &&
          namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
          decide (a ≠ q.1)) =
      ((uniformOfFintype α).bind fun a' => (uniformOfFintype (Fin Q → α)).map fun t' =>
        namesFreshAt A s (forkTape p t (Function.update t p a)) p &&
          namesFreshAt A s (forkTape p t (Function.update t' p a')) p &&
          decide (a ≠ a')) := fun s a t => uniformOfFintype_map_prod _
  have c_pair : ∀ s : S, ∀ a : α, ∀ t : Fin Q → α,
      ((uniformOfFintype α).bind fun a' => (uniformOfFintype (Fin Q → α)).map fun t' =>
        namesFreshAt A s (forkTape p t (Function.update t p a)) p &&
          namesFreshAt A s (forkTape p t (Function.update t' p a')) p &&
          decide (a ≠ a')) =
      (uniformOfFintype (α × (Fin Q → α))).map fun q =>
        namesFreshAt A s (forkTape p t (Function.update t p a)) p &&
          namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
          decide (a ≠ q.1) := fun s a t =>
    (uniformOfFintype_map_prod (fun q : α × (Fin Q → α) =>
      namesFreshAt A s (forkTape p t (Function.update t p a)) p &&
        namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
        decide (a ≠ q.1))).symm
  have c_comm : ∀ s : S, ∀ a : α, ((uniformOfFintype (Fin Q → α)).bind fun t =>
      (uniformOfFintype (α × (Fin Q → α))).map fun q =>
        namesFreshAt A s (forkTape p t (Function.update t p a)) p &&
          namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
          decide (a ≠ q.1)) =
      ((uniformOfFintype (α × (Fin Q → α))).bind fun q =>
        (uniformOfFintype (Fin Q → α)).map fun t =>
          namesFreshAt A s (forkTape p t (Function.update t p a)) p &&
            namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
            decide (a ≠ q.1)) := fun s a => bind_map_comm _ _ _
  have c_m1 : ∀ s : S, ∀ a : α, ∀ q : α × (Fin Q → α),
      (uniformOfFintype (Fin Q → α)).map (fun t =>
        namesFreshAt A s (forkTape p t (Function.update t p a)) p &&
          namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
          decide (a ≠ q.1)) =
      (uniformOfFintype (Fin Q → α)).bind fun t => (uniformOfFintype (Fin Q → α)).map
        fun τ => namesFreshAt A s (forkTape p t (Function.update τ p a)) p &&
          namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
          decide (a ≠ q.1) := by
    intro s a q
    have m1 := uniformOfFintype_bind_map_forkTape (Q := Q) (α := α) p
    have e3 : ∀ t τ : Fin Q → α, (namesFreshAt A s
        (forkTape p (forkTape p t τ) (Function.update (forkTape p t τ) p a)) p &&
        namesFreshAt A s (forkTape p (forkTape p t τ) (Function.update q.2 p q.1)) p &&
        decide (a ≠ q.1)) =
        (namesFreshAt A s (forkTape p t (Function.update τ p a)) p &&
          namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
          decide (a ≠ q.1)) := fun t τ => by
      rw [forkTape_forkTape_update, forkTape_forkTape_left]
    calc (uniformOfFintype (Fin Q → α)).map (fun t =>
              namesFreshAt A s (forkTape p t (Function.update t p a)) p &&
                namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
                decide (a ≠ q.1))
        = ((uniformOfFintype (Fin Q → α)).bind fun t =>
            (uniformOfFintype (Fin Q → α)).map (forkTape p t)).map (fun w =>
              namesFreshAt A s (forkTape p w (Function.update w p a)) p &&
                namesFreshAt A s (forkTape p w (Function.update q.2 p q.1)) p &&
                decide (a ≠ q.1)) := by
          rw [m1]
      _ = (uniformOfFintype (Fin Q → α)).bind fun t =>
            (uniformOfFintype (Fin Q → α)).map fun τ =>
              namesFreshAt A s (forkTape p t (Function.update τ p a)) p &&
                namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
                decide (a ≠ q.1) := by
          rw [PMF.map_bind]
          congr 1
          funext t
          rw [PMF.map_comp]
          congr 1
          funext τ
          exact e3 t τ
  have c_uncomm1 : ∀ s : S, ∀ a : α, ((uniformOfFintype (α × (Fin Q → α))).bind fun q =>
      (uniformOfFintype (Fin Q → α)).bind fun t => (uniformOfFintype (Fin Q → α)).map
        fun τ => namesFreshAt A s (forkTape p t (Function.update τ p a)) p &&
          namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
          decide (a ≠ q.1)) =
      ((uniformOfFintype (Fin Q → α)).bind fun t =>
        (uniformOfFintype (α × (Fin Q → α))).bind fun q =>
          (uniformOfFintype (Fin Q → α)).map fun τ =>
            namesFreshAt A s (forkTape p t (Function.update τ p a)) p &&
              namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
              decide (a ≠ q.1)) := fun s a => PMF.bind_comm _ _ _
  have c_uncomm2 : ∀ s : S, ∀ a : α, ∀ t : Fin Q → α,
      ((uniformOfFintype (α × (Fin Q → α))).bind fun q =>
        (uniformOfFintype (Fin Q → α)).map fun τ =>
          namesFreshAt A s (forkTape p t (Function.update τ p a)) p &&
            namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
            decide (a ≠ q.1)) =
      ((uniformOfFintype (Fin Q → α)).bind fun τ =>
        (uniformOfFintype (α × (Fin Q → α))).map fun q =>
          namesFreshAt A s (forkTape p t (Function.update τ p a)) p &&
            namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
            decide (a ≠ q.1)) := fun s a t => bind_map_comm _ _ _
  have c_frompair : ∀ s : S, ∀ a : α, ∀ t τ : Fin Q → α,
      (uniformOfFintype (α × (Fin Q → α))).map (fun q =>
        namesFreshAt A s (forkTape p t (Function.update τ p a)) p &&
          namesFreshAt A s (forkTape p t (Function.update q.2 p q.1)) p &&
          decide (a ≠ q.1)) =
      ((uniformOfFintype α).bind fun a' => (uniformOfFintype (Fin Q → α)).map fun t' =>
        namesFreshAt A s (forkTape p t (Function.update τ p a)) p &&
          namesFreshAt A s (forkTape p t (Function.update t' p a')) p &&
          decide (a ≠ a')) := fun s a t τ => uniformOfFintype_map_prod _
  have c_uncomm3 : ∀ s : S, ∀ a : α, ∀ t : Fin Q → α,
      ((uniformOfFintype (Fin Q → α)).bind fun τ => (uniformOfFintype α).bind fun a' =>
        (uniformOfFintype (Fin Q → α)).map fun t' =>
          namesFreshAt A s (forkTape p t (Function.update τ p a)) p &&
            namesFreshAt A s (forkTape p t (Function.update t' p a')) p &&
            decide (a ≠ a')) =
      ((uniformOfFintype α).bind fun a' => (uniformOfFintype (Fin Q → α)).bind fun τ =>
        (uniformOfFintype (Fin Q → α)).map fun t' =>
          namesFreshAt A s (forkTape p t (Function.update τ p a)) p &&
            namesFreshAt A s (forkTape p t (Function.update t' p a')) p &&
            decide (a ≠ a')) := fun s a t => PMF.bind_comm _ _ _
  have d_step : ∀ s : S, ∀ a : α, ∀ t : Fin Q → α, ∀ a' : α,
      ((uniformOfFintype (Fin Q → α)).bind fun τ => (uniformOfFintype (Fin Q → α)).map
        fun t' => namesFreshAt A s (forkTape p t (Function.update τ p a)) p &&
          namesFreshAt A s (forkTape p t (Function.update t' p a')) p &&
          decide (a ≠ a')) =
      (uniformOfFintype (α → Fin Q → α)).map fun σ =>
        namesFreshAt A s (forkTape p t (Function.update (σ a) p a)) p &&
          namesFreshAt A s (forkTape p t (Function.update (σ a') p a')) p &&
          decide (a ≠ a') := by
    intro s a t a'
    by_cases h : a = a'
    · subst h
      have efalse : ∀ τ t' : Fin Q → α,
          (namesFreshAt A s (forkTape p t (Function.update τ p a)) p &&
            namesFreshAt A s (forkTape p t (Function.update t' p a)) p &&
            decide (a ≠ a)) = false := by
        intro τ t'
        simp
      have mc1 : (uniformOfFintype (Fin Q → α)).map (fun _ : Fin Q → α => false) =
          PMF.pure false := PMF.map_const _ _
      have mc2 : (uniformOfFintype (α → Fin Q → α)).map (fun _ : α → Fin Q → α => false) =
          PMF.pure false := PMF.map_const _ _
      simp only [efalse, mc1, mc2, PMF.bind_const]
    · exact (map_eval_pair_uniform a a' h _).symm
  have f1 : ∀ s : S, ∀ a : α, ∀ t : Fin Q → α,
      ((uniformOfFintype α).bind fun a' => (uniformOfFintype (α → Fin Q → α)).map fun σ =>
        namesFreshAt A s (forkTape p t (Function.update (σ a) p a)) p &&
          namesFreshAt A s (forkTape p t (Function.update (σ a') p a')) p &&
          decide (a ≠ a')) =
      ((uniformOfFintype (α → Fin Q → α)).bind fun σ => (uniformOfFintype α).map fun a' =>
        namesFreshAt A s (forkTape p t (Function.update (σ a) p a)) p &&
          namesFreshAt A s (forkTape p t (Function.update (σ a') p a')) p &&
          decide (a ≠ a')) := fun s a t => bind_map_comm _ _ _
  have f2 : ∀ s : S, ((uniformOfFintype α).bind fun a =>
      (uniformOfFintype (Fin Q → α)).bind fun t =>
        (uniformOfFintype (α → Fin Q → α)).bind fun σ => (uniformOfFintype α).map fun a' =>
          namesFreshAt A s (forkTape p t (Function.update (σ a) p a)) p &&
            namesFreshAt A s (forkTape p t (Function.update (σ a') p a')) p &&
            decide (a ≠ a')) =
      ((uniformOfFintype (Fin Q → α)).bind fun t => (uniformOfFintype α).bind fun a =>
        (uniformOfFintype (α → Fin Q → α)).bind fun σ => (uniformOfFintype α).map fun a' =>
          namesFreshAt A s (forkTape p t (Function.update (σ a) p a)) p &&
            namesFreshAt A s (forkTape p t (Function.update (σ a') p a')) p &&
            decide (a ≠ a')) := fun s => PMF.bind_comm _ _ _
  have f3 : ∀ s : S, ∀ t : Fin Q → α, ((uniformOfFintype α).bind fun a =>
      (uniformOfFintype (α → Fin Q → α)).bind fun σ => (uniformOfFintype α).map fun a' =>
        namesFreshAt A s (forkTape p t (Function.update (σ a) p a)) p &&
          namesFreshAt A s (forkTape p t (Function.update (σ a') p a')) p &&
          decide (a ≠ a')) =
      ((uniformOfFintype (α → Fin Q → α)).bind fun σ => (uniformOfFintype α).bind fun a =>
        (uniformOfFintype α).map fun a' =>
          namesFreshAt A s (forkTape p t (Function.update (σ a) p a)) p &&
            namesFreshAt A s (forkTape p t (Function.update (σ a') p a')) p &&
            decide (a ≠ a')) := fun s t => PMF.bind_comm _ _ _
  have per_s : ∀ s : S, ((uniformOfFintype (Fin Q → α)).bind fun t =>
      (uniformOfFintype (Fin Q → α)).map fun t' =>
        namesFreshAt A s t p && namesFreshAt A s (forkTape p t t') p &&
          decide (t p ≠ t' p)) =
      ((uniformOfFintype (Fin Q → α)).bind fun t =>
        (uniformOfFintype (α → Fin Q → α)).bind fun σ => (uniformOfFintype α).bind fun v =>
          (uniformOfFintype α).map fun v' =>
            namesFreshAt A s (forkTape p t (Function.update (σ v) p v)) p &&
              namesFreshAt A s (forkTape p t (Function.update (σ v') p v')) p &&
              decide (v ≠ v')) := by
    intro s
    simp only [a_step s]
    simp only [b_pair s]
    rw [b_comm s]
    simp only [b_apply s]
    rw [b_uncomm1 s]
    simp only [b_uncomm2 s]
    simp only [b_frompair s]
    simp only [c_pair s]
    simp only [c_comm s]
    simp only [c_m1 s]
    simp only [c_uncomm1 s]
    simp only [c_uncomm2 s]
    simp only [c_frompair s]
    simp only [c_uncomm3 s]
    simp only [d_step s]
    simp only [f1 s]
    rw [f2 s]
    simp only [f3 s]
  have fork_eq : ((fork X A).map fun r => decide (r.map Prod.fst = some p)) =
      (X.bind fun s => (uniformOfFintype (Fin Q → α)).bind fun t =>
        (uniformOfFintype (Fin Q → α)).map fun t' =>
          namesFreshAt A s t p && namesFreshAt A s (forkTape p t t') p &&
            decide (t p ≠ t' p)) := by
    unfold fork
    rw [PMF.map_bind]
    congr 1
    funext s
    rw [PMF.map_bind]
    congr 1
    funext t
    rw [PMF.map_comp]
    congr 1
    funext t'
    exact forkWith_bit_eq A s t t' p
  have rhs_eq : ((replayInput X).bind fun x => (uniformOfFintype α).bind fun v =>
      (uniformOfFintype α).map fun v' =>
        replayBit A p x v && replayBit A p x v' && decide (v ≠ v')) =
      (X.bind fun s => (uniformOfFintype (Fin Q → α)).bind fun t =>
        (uniformOfFintype (α → Fin Q → α)).bind fun σ => (uniformOfFintype α).bind fun v =>
          (uniformOfFintype α).map fun v' =>
            namesFreshAt A s (forkTape p t (Function.update (σ v) p v)) p &&
              namesFreshAt A s (forkTape p t (Function.update (σ v') p v')) p &&
              decide (v ≠ v')) := by
    unfold replayInput
    rw [PMF.bind_bind]
    congr 1
    funext s
    rw [PMF.bind_bind]
    congr 1
    funext t
    rw [PMF.bind_map]
    congr 1
  congr 1
  rw [fork_eq]
  simp only [per_s]
  exact rhs_eq.symm

end Cslib.Crypto.Framework
