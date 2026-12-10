/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.Fagin.Iso

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin.Tests.Iso

open MetaMathlibExt.Complexity.KeyTheorems.Fagin

/-- The two-vertex graph with the single edge `0 → 1`. -/
def edgeGraph : FaginGraph := (2, [false, true, false, false])

/-- The two-vertex graph without edges. -/
def emptyGraph : FaginGraph := (2, [false, false, false, false])

-- Swapping the two vertices turns the edge `0 → 1` into `1 → 0`.
example : relabel edgeGraph (Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩) =
    (2, [false, false, true, false]) := by decide

-- A relabelling keeps the edge table canonical even when the input table is short.
example : relabel (2, [true]) 1 = (2, [true, false, false, false]) := by decide

example : faginIso edgeGraph (2, [false, false, true, false]) :=
  faginIso_relabel edgeGraph (Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩)

example : ¬ faginIso edgeGraph emptyGraph := by
  rintro ⟨_, σ, hσ⟩
  have h := (hσ ⟨0, by decide⟩ ⟨1, by decide⟩).1 rfl
  revert h
  generalize σ ⟨0, by decide⟩ = a
  generalize σ ⟨1, by decide⟩ = b
  fin_cases a <;> fin_cases b <;> exact Bool.false_ne_true

example (S : ℕ → List (Fin 3) → Prop) (ρ : ℕ → Fin 3) : NFO.Eval S (atLeast 3) ρ := by
  rw [eval_atLeast]

example (S : ℕ → List (Fin 3) → Prop) (ρ : ℕ → Fin 3) : ¬ NFO.Eval S (atLeast 4) ρ := by
  rw [eval_atLeast]
  decide

-- The isomorphism type of a graph holds in its relabellings and fails in a non-isomorphic graph.
example (σ : Equiv.Perm (Fin 2)) (extra : ℕ → List (Fin (relabel edgeGraph σ).1) → Prop)
    (ρ : ℕ → Fin (relabel edgeGraph σ).1) :
    NFO.Eval (faginBase (relabel edgeGraph σ) extra) (isoType edgeGraph) ρ :=
  (eval_isoType _ _ extra ρ).2 (faginIso_relabel edgeGraph σ)

example (extra : ℕ → List (Fin emptyGraph.1) → Prop) (ρ : ℕ → Fin emptyGraph.1) :
    ¬ NFO.Eval (faginBase emptyGraph extra) (isoType edgeGraph) ρ := by
  rw [eval_isoType]
  rintro ⟨_, σ, hσ⟩
  have h := (hσ ⟨0, by decide⟩ ⟨1, by decide⟩).1 rfl
  revert h
  generalize σ ⟨0, by decide⟩ = a
  generalize σ ⟨1, by decide⟩ = b
  fin_cases a <;> fin_cases b <;> exact Bool.false_ne_true

-- The reverse of the standard order on `Fin 3` is the standard order relabelled.
example : ∃ e : Equiv.Perm (Fin 3), ∀ a b, b < a ↔ e a < e b :=
  exists_perm_of_strictTotal (fun a b => b < a) (fun a => lt_irrefl a)
    (fun _ _ _ h₁ h₂ => h₂.trans h₁) (fun _ _ h => (lt_or_gt_of_ne h).symm)

-- Truth of a sentence transfers along an isomorphism.
example (σ : Equiv.Perm (Fin 2)) :
    NFO.Eval (faginBase edgeGraph (fun _ _ => False)) (isoType edgeGraph)
      (fun _ => ⟨0, by decide⟩) ↔
      NFO.Eval (faginBase (relabel edgeGraph σ)
        (fun j l => (fun _ _ => False) j (l.map (relabelEquiv edgeGraph σ).symm)))
        (isoType edgeGraph) (fun _ => relabelEquiv edgeGraph σ ⟨0, by decide⟩) :=
  eval_faginBase_iso (relabelEquiv edgeGraph σ) (faginEdge_relabel edgeGraph σ) _ _
    (free_isoType edgeGraph) _ _

end MetaMathlibExt.Complexity.KeyTheorems.Fagin.Tests.Iso
