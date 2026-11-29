/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.BDD.Quantify
public import Mathlib.Logic.Function.DependsOn

/-!
# Relational product of ROBDDs

For two BDDs, conjoin them with `BDD.apply` and then quantify the primed variables with
`BDD.existsVar`. Given disjoint kept and primed variable lists, suppose the two input
functions depend only on the kept and primed variables and on the primed variables,
respectively. The result is true precisely when one assignment to the primed variables
makes both inputs true at the given assignment to the kept variables. This evaluation
statement does not require the inputs to be ordered. If both inputs are ROBDDs in the
natural order on variable indices, the result is the unique ROBDD for this function.

## References

- Joost-Pieter Katoen, *Model Checking*, RWTH Aachen University, 2019/20,
  Lecture 18, "Reduced Ordered Binary Decision Diagrams", slides 10/47 (quantification)
  and 34/47 (canonicity): https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec18.pdf
- Joost-Pieter Katoen, *Model Checking*, RWTH Aachen University, 2019/20,
  Lecture 19, "Symbolic Model Checking with BDDs", slide 22/40 (symbolic predecessor):
  https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec19.pdf
-/

public section

set_option autoImplicit false

namespace Cslib.Logic.LegacyPL.BDD

/-- **Ordering of an ROBDD.** In a reduced ordered binary decision diagram, all variable
indices are at least zero and strictly increase along every path. -/
theorem IsROBDD.orderedFrom {t : BDD} (h : IsROBDD t) : OrderedFrom 0 t := h.1

private theorem eval_foldr_existsVar (xs : List Nat) (t : BDD) (σ : Nat → Bool) :
    (xs.foldr existsVar t).eval σ = true ↔
      ∃ ρ : Nat → Bool, (∀ i ∉ xs, ρ i = σ i) ∧ t.eval ρ = true := by
  induction xs generalizing σ with
  | nil =>
    change t.eval σ = true ↔ _
    constructor
    · exact fun h ↦ ⟨σ, fun _ _ ↦ rfl, h⟩
    · rintro ⟨ρ, hρ, h⟩
      rwa [show ρ = σ from funext fun i ↦ hρ i (by simp)] at h
  | cons x xs ih =>
    rw [List.foldr_cons, eval_existsVar]
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨ρ, hρ, h⟩ := (ih _).mp hb
      refine ⟨ρ, fun i hi ↦ ?_, h⟩
      have hix : i ≠ x := fun he ↦ hi (List.mem_cons.mpr (Or.inl he))
      rw [hρ i (fun hm ↦ hi (List.mem_cons_of_mem _ hm)), Function.update_of_ne hix]
    · rintro ⟨ρ, hρ, h⟩
      refine ⟨ρ x, (ih _).mpr ⟨ρ, fun i hi ↦ ?_, h⟩⟩
      by_cases hix : i = x
      · subst i
        simp
      · rw [Function.update_of_ne hix]
        exact hρ i (by simp [hix, hi])

/-- **Relational product of ROBDDs.** Let `kept` and `primed` be disjoint lists of variable
indices, and let `tf` and `tg` be BDDs whose evaluations depend only on `kept` together
with `primed` and on `primed` alone, respectively. Conjoin the diagrams with `apply` and
existentially quantify the variables of `primed`, with the first listed variable outermost.
The result `r` is true under a total valuation $\sigma$ iff both inputs are true under a
common total valuation agreeing with $\sigma$ on `kept`. Thus only the kept values of
$\sigma$ matter, and the inputs need not be ordered. If `primed` is empty, the result is
just the conjunction and `tg.eval` is constant.

If both inputs are ROBDDs for the natural order on variable indices, the result is an
ROBDD and is unique: any ROBDD evaluating to the same function on all total valuations
equals `r`.

See Joost-Pieter Katoen, *Model Checking* (2019/20), Lecture 18, slides 10/47 and 34/47,
and Lecture 19, slide 22/40. -/
theorem relational_product_spec (kept primed : List Nat) (hdisj : kept.Disjoint primed)
    {tf tg : BDD}
    (hdepF : DependsOn tf.eval {i | i ∈ kept ∨ i ∈ primed})
    (hdepG : DependsOn tg.eval {i | i ∈ primed}) :
    let r := primed.foldr existsVar (apply (· && ·) tf tg)
    (∀ σ : Nat → Bool, r.eval σ = true ↔
      ∃ ρ : Nat → Bool, (∀ i ∈ kept, ρ i = σ i) ∧ tf.eval ρ = true ∧ tg.eval ρ = true) ∧
    (IsROBDD tf → IsROBDD tg →
      IsROBDD r ∧ ∀ u, IsROBDD u → (∀ σ, u.eval σ = r.eval σ) → u = r) := by
  dsimp only
  constructor
  · intro σ
    rw [eval_foldr_existsVar]
    simp only [eval_apply, Bool.and_eq_true]
    constructor
    · rintro ⟨ρ, hρ, htf, htg⟩
      exact ⟨ρ, fun i hi ↦ hρ i (List.disjoint_left.mp hdisj hi), htf, htg⟩
    · rintro ⟨ρ, hρ, htf, htg⟩
      let τ : Nat → Bool := fun i ↦ if i ∈ primed then ρ i else σ i
      have hτ (i : Nat) (hi : i ∉ primed) : τ i = σ i := by simp [τ, hi]
      have hF : tf.eval τ = tf.eval ρ := hdepF fun i hi ↦ by
        change i ∈ kept ∨ i ∈ primed at hi
        rcases hi with hk | hp
        · rw [hτ i (List.disjoint_left.mp hdisj hk), hρ i hk]
        · simp [τ, hp]
      have hG : tg.eval τ = tg.eval ρ := hdepG fun i hi ↦ by
        change i ∈ primed at hi
        simp [τ, hi]
      exact ⟨τ, hτ, hF.trans htf, hG.trans htg⟩
  · intro htf htg
    have hR (xs : List Nat) : IsROBDD (xs.foldr existsVar (apply (· && ·) tf tg)) := by
      induction xs with
      | nil => exact isROBDD_apply _ htf htg
      | cons i xs ih => exact isROBDD_existsVar i ih.orderedFrom
    exact ⟨hR primed, fun u hu heq ↦ (eq_iff_eval_eq hu (hR primed)).mpr heq⟩

end Cslib.Logic.LegacyPL.BDD
