/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

private def runBlock {V S : Type*} (x : V → Bool) : List ((S → V) × (S → Bool → S)) → S → S
  | [],u => u
  | (index,step) :: layers,u => runBlock x layers (step u (x (index u)))
private lemma runBlock_visible {V S : Type*} (x y : V → Bool)
    (layers : List ((S → V) × (S → Bool → S)))
    (agree : ∀ l ∈ layers, ∀ s, x (l.1 s) = y (l.1 s)) (u : S) :
    runBlock x layers u = runBlock y layers u := by
  induction layers generalizing u with
  | nil => rfl
  | cons l tail ih =>
    obtain ⟨idx,step⟩ := l
    simp only [runBlock]; rw [agree (idx,step) (List.mem_cons_self) u]
    exact ih (fun l hl s => agree l (List.mem_cons_of_mem _ hl) s) _
private lemma run_append {V S : Type*} (x : V → Bool) (A B : List ((S → V) × (S → Bool → S))) (u) :
    runBlock x (A++B) u = runBlock x B (runBlock x A u) := by
  induction A generalizing u with
  | nil => rfl
  | cons l tail ih => obtain ⟨idx,step⟩ := l; exact ih _

/-- **Simulating visible blocks of a branching program.** A finite-width binary branching
program starts in one of $w$ states. Each layer selects an input variable using the current
state, then updates the state from that state and the queried bit. Partition its layers into
$t$ consecutive blocks; each block is assigned to a forehead player who sees all variables
queried at any state in that block. If $w\le2^b$, those players can broadcast one $b$-bit
word per block, in order. Their final decoded state is exactly the program's terminal state,
so the simulation uses $tb$ bits. Each sender uses only the previous word and its visible
inputs, and may be assigned more than one block.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 8, proof of Theorem 8.6, pp. 102–103.
This proves simulation for a supplied visible partition; the theorem's combinatorial
construction of an input embedding and a partition is not part of the claim. -/
theorem visible_block_simulation {V P : Type*} {t b w : ℕ} (start : Fin w) (size : w ≤ 2 ^ b)
    (hidden : V → P) (speaker : Fin t → P)
    (blocks : Fin t → List ((Fin w → V) × (Fin w → Bool → Fin w)))
    (visible : ∀ j, ∀ l ∈ blocks j, ∀ s, hidden (l.1 s) ≠ speaker j) :
    ∃ (init : Fin b → Bool) (decode : (Fin b → Bool) → Fin w)
      (msg : (j : Fin t) → (Fin b → Bool) →
        ({v : V // hidden v ≠ speaker j} → Bool) → Fin b → Bool),
      ∀ x : V → Bool,
        decode ((List.finRange t).foldl (fun word j => msg j word (fun v => x v.val)) init) =
          ((List.ofFn blocks).flatten.foldl (fun u l => l.2 u (x (l.1 u))) start) := by
  classical
  have : Nonempty (Fin w) := ⟨start⟩
  obtain ⟨enc⟩ : Nonempty (Fin w ↪ (Fin b → Bool)) := Function.Embedding.nonempty_of_card_le
    (by simpa [Fintype.card_fun] using size)
  let dec := Function.invFun enc
  have left (s) : dec (enc s) = s := Function.leftInverse_invFun enc.injective _
  let view (j : Fin t) (data : {v : V // hidden v ≠ speaker j} → Bool) (v : V) :=
    if h : hidden v ≠ speaker j then data ⟨v,h⟩ else false
  let msg (j word data) := enc (runBlock (view j data) (blocks j) (dec word))
  refine ⟨enc start,dec,msg,?_⟩; intro x
  have single (j) (s : Fin w) : msg j (enc s) (fun v => x v.val) =
      enc (runBlock x (blocks j) s) := by
    dsimp only [msg]; rw [left]; congr 1; apply runBlock_visible; intro l hl u
    simp [view,visible j l hl u]
  have chain (J : List (Fin t)) (s : Fin w) :
      J.foldl (fun word j => msg j word (fun v => x v.val)) (enc s) =
        enc (runBlock x (J.flatMap blocks) s) := by
    induction J generalizing s with
    | nil => rfl
    | cons j J ih => simp only [List.foldl_cons,List.flatMap_cons,single,ih,run_append]
  rw [chain,left]; have flat : (List.finRange t).flatMap blocks = (List.ofFn blocks).flatten := by
    rw [List.ofFn_eq_map,List.flatMap_def]
  rw [flat]
  have eval (ls : List ((Fin w → V) × (Fin w → Bool → Fin w))) (u : Fin w) :
      runBlock x ls u = ls.foldl (fun state layer => layer.2 state (x (layer.1 state))) u := by
    induction ls generalizing u with
    | nil => rfl
    | cons l ls ih => obtain ⟨idx,step⟩ := l; exact ih _
  exact eval _ _

end MathlibExt.Computability.CommunicationComplexity
