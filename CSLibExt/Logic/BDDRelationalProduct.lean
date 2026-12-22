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

If the kept and primed variable lists are disjoint, the first diagram depends only on their
union and the second only on the primed variables, then conjoining the two diagrams and
existentially abstracting the primed variables gives a diagram that is true at a valuation
exactly when some valuation agreeing with it on the kept variables satisfies both inputs,
and its evaluation depends only on the kept variables. Variable indices specify the ordering
of both inputs.

## Main results

- `MathlibExt.Logic.BDDRelationalProductWanted.relational_product_spec` proves the
  common-witness semantics, kept-variable dependence, ROBDD preservation, and uniqueness.

## References

- J.-P. Katoen, *Model Checking*, RWTH Aachen University, 2019/20, Lecture 18,
  "Reduced Ordered Binary Decision Diagrams" (logical operations, quantification, canonicity),
  https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec18.pdf;
  Lecture 19, "Symbolic Model Checking with BDDs" (symbolic predecessor),
  https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec19.pdf.
-/

@[expose] public section

namespace MathlibExt.Logic.BDDRelationalProductWanted

open Cslib.Logic.LegacyPL Cslib.Logic.LegacyPL.BDD

/-- Relational product of ordered binary decision diagrams. Variable indices encode the fixed
variable ordering. The lists `kept` and `primed` are disjoint; `tf.eval` represents a switching
function of their union, and `tg.eval` represents a switching function of `primed` alone.

Conjoin the diagrams with `apply` and existentially quantify each primed variable with
`existsVar`, with the first listed variable outermost. The resulting diagram evaluates to
true exactly when one common valuation, agreeing with the given valuation on `kept`, makes
both inputs true. Its evaluation depends only on the kept variables. If both inputs are
ROBDDs, the result is an ROBDD and is the unique ROBDD representing that function.

In symbolic model checking, taking `tf` to represent the transition relation and `tg` the
state set renamed to primed variables gives the states with a successor in that set.

Source: J.-P. Katoen, *Model Checking*, RWTH Aachen University, 2019/20, Lecture 18,
"Reduced Ordered Binary Decision Diagrams" (logical operations, quantification, canonicity),
https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec18.pdf;
Lecture 19, "Symbolic Model Checking with BDDs" (symbolic predecessor),
https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec19.pdf. -/
public theorem relational_product_spec
    (kept primed : List Nat) (hdisj : kept.Disjoint primed) (tf tg : BDD)
    (horderedF : OrderedFrom 0 tf) (horderedG : OrderedFrom 0 tg)
    (hdepF : DependsOn tf.eval {i | i ∈ kept ∨ i ∈ primed})
    (hdepG : DependsOn tg.eval {i | i ∈ primed}) :
    let r := primed.foldr existsVar (apply (· && ·) tf tg)
    (∀ σ : Nat → Bool, r.eval σ = true ↔
      ∃ ρ : Nat → Bool, (∀ i ∈ kept, ρ i = σ i) ∧
        tf.eval ρ = true ∧ tg.eval ρ = true) ∧
    DependsOn r.eval {i | i ∈ kept} ∧
    (IsROBDD tf → IsROBDD tg →
      IsROBDD r ∧ ∀ u : BDD, IsROBDD u →
        (∀ σ : Nat → Bool, u.eval σ = r.eval σ) → u = r)
    := by
  have abstract_spec (xs ks : List Nat) (t : BDD) (hd : ks.Disjoint xs)
      (hf : DependsOn t.eval {i | i ∈ ks ∨ i ∈ xs}) (σ : Nat → Bool) :
      (xs.foldr existsVar t).eval σ = true ↔
        ∃ ρ : Nat → Bool, (∀ i ∈ ks, ρ i = σ i) ∧ t.eval ρ = true := by
    induction xs generalizing ks σ with
    | nil =>
      change t.eval σ = true ↔ _
      constructor
      · exact fun h ↦ ⟨σ, fun _ _ ↦ rfl, h⟩
      · rintro ⟨ρ, hρ, ht⟩
        have he : t.eval ρ = t.eval σ := hf fun i hi ↦ hρ i (by simpa using hi)
        exact he.symm.trans ht
    | cons x xs ih =>
      let ks' := if x ∈ xs then ks else x :: ks
      have hk (i : Nat) (hi : i ∈ ks) : i ∈ ks' := by
        dsimp only [ks']
        split
        · exact hi
        · exact List.mem_cons_of_mem x hi
      have hx : x ∈ ks' ∨ x ∈ xs := by
        by_cases h : x ∈ xs <;> simp [ks', h]
      have hd' : ks'.Disjoint xs := by
        have htail := List.disjoint_of_disjoint_cons_right hd
        by_cases h : x ∈ xs <;> simp [ks', h, htail]
      have hf' : DependsOn t.eval {i | i ∈ ks' ∨ i ∈ xs} := hf.mono fun i hi ↦ by
        rcases hi with hi | hi
        · exact Or.inl (hk i hi)
        · rcases List.mem_cons.mp hi with rfl | hi
          · exact hx
          · exact Or.inr hi
      rw [List.foldr_cons, eval_existsVar]
      constructor
      · rintro ⟨b, hb⟩
        obtain ⟨ρ, hρ, ht⟩ := (ih ks' hd' hf' _).mp hb
        refine ⟨ρ, fun i hi ↦ ?_, ht⟩
        rw [hρ i (hk i hi), Function.update_of_ne]
        exact fun he ↦ List.disjoint_left.mp hd hi (List.mem_cons.mpr (Or.inl he))
      · rintro ⟨ρ, hρ, ht⟩
        refine ⟨ρ x, (ih ks' hd' hf' _).mpr ⟨ρ, fun i hi ↦ ?_, ht⟩⟩
        by_cases hix : i = x
        · subst i
          simp
        · rw [Function.update_of_ne hix]
          apply hρ i
          by_cases h : x ∈ xs
          · simpa [ks', h] using hi
          · exact (List.mem_cons.mp (by simpa [ks', h] using hi)).resolve_left hix
  have hdep : DependsOn (apply (· && ·) tf tg).eval {i | i ∈ kept ∨ i ∈ primed} := by
    intro σ τ h
    simp only [eval_apply]
    exact congrArg₂ (· && ·) (hdepF h) (hdepG (fun i hi ↦ h i (Or.inr hi)))
  have hspec (σ : Nat → Bool) :
      (primed.foldr existsVar (apply (· && ·) tf tg)).eval σ = true ↔
        ∃ ρ : Nat → Bool, (∀ i ∈ kept, ρ i = σ i) ∧
          tf.eval ρ = true ∧ tg.eval ρ = true := by
    simpa only [eval_apply, Bool.and_eq_true] using
      abstract_spec primed kept (apply (· && ·) tf tg) hdisj hdep σ
  refine ⟨hspec, ?_, ?_⟩
  · intro σ τ h
    apply Bool.eq_iff_iff.mpr
    rw [hspec, hspec]
    constructor
    · rintro ⟨ρ, hρ, hf, hg⟩
      exact ⟨ρ, fun i hi ↦ (hρ i hi).trans (h i hi), hf, hg⟩
    · rintro ⟨ρ, hρ, hf, hg⟩
      exact ⟨ρ, fun i hi ↦ (hρ i hi).trans (h i hi).symm, hf, hg⟩
  · intro hf hg
    have hr (xs : List Nat) : IsROBDD (xs.foldr existsVar (apply (· && ·) tf tg)) := by
      induction xs with
      | nil => exact isROBDD_apply _ ⟨horderedF, hf.2⟩ ⟨horderedG, hg.2⟩
      | cons i xs ih => exact isROBDD_existsVar i ih.1
    exact ⟨hr primed, fun u hu he ↦ (eq_iff_eval_eq hu (hr primed)).mpr he⟩

end MathlibExt.Logic.BDDRelationalProductWanted
