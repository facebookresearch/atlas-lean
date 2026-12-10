/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.TQBFDefs

/-!
# Evaluating quantified CNF formulas: blocks of quantifiers and framing

Lemmas about `EvalQBF`, the evaluation of a quantified CNF formula under an assignment, used by
the PSPACE-hardness reduction to TQBF:

* `evalQBF_exists_append`, `evalQBF_forall_append`: a block of existential (universal)
  quantifiers over a list of variables `vs` holds iff some (every) assignment that agrees with
  the current one outside `vs` makes the rest hold.
* `evalQBF_append_frame`: clauses that mention no variable quantified by the prefix can be pulled
  out of the matrix.
* `satisfies_congr_iff`, `satisfies_relabel`: satisfaction depends only on the variables that occur,
  and commutes with renaming variables.
-/

@[expose] public section

namespace Cslib.Complexity.TQBF

open MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete Cslib.Logic.LegacyPL

/-! ### Satisfaction -/

/-- Satisfaction of a CNF formula depends only on the values of the variables occurring in it. -/
theorem satisfies_congr_iff {σ τ : ℕ → Bool} {φ : CNF}
    (h : ∀ c ∈ φ, ∀ l ∈ c, σ l.1 = τ l.1) : CNF.Satisfies σ φ ↔ CNF.Satisfies τ φ := by
  simp only [CNF.satisfies_def, CNFClause.satisfies_def]
  constructor
  · intro hs c hc
    obtain ⟨l, hl, hv⟩ := hs c hc
    exact ⟨l, hl, (h c hc l hl).symm.trans hv⟩
  · intro hs c hc
    obtain ⟨l, hl, hv⟩ := hs c hc
    exact ⟨l, hl, (h c hc l hl).trans hv⟩

/-- Updating the assignment at a variable that does not occur in a CNF formula does not change
whether the formula is satisfied. -/
private theorem satisfies_update_of_forall_ne {φ : CNF} {v : ℕ} (h : ∀ c ∈ φ, ∀ l ∈ c, l.1 ≠ v)
    (σ : ℕ → Bool) (b : Bool) :
    CNF.Satisfies (Function.update σ v b) φ ↔ CNF.Satisfies σ φ :=
  satisfies_congr_iff fun c hc l hl => Function.update_of_ne (h c hc l hl) _ _

/-- An assignment satisfies a concatenation of CNF formulas, one for each element of a list, iff
it satisfies each of them. -/
theorem satisfies_flatMap {β : Type*} (σ : ℕ → Bool) (L : List β) (F : β → CNF) :
    CNF.Satisfies σ (L.flatMap F) ↔ ∀ b ∈ L, CNF.Satisfies σ (F b) := by
  simp only [CNF.satisfies_def, List.mem_flatMap, forall_exists_index, and_imp]
  exact ⟨fun H b hb c hc => H c b hb hc, fun H c b hb hc => H b hb c hc⟩

/-- **Renaming the variables of a CNF formula.** For $f : \mathbb{N} \to \mathbb{N}$ and a CNF
formula $\varphi$, the formula obtained by replacing every literal $(v, b)$ of $\varphi$ by
$(f(v), b)$. -/
def relabel (f : ℕ → ℕ) (φ : CNF) : CNF :=
  φ.map fun c => c.map fun l => (f l.1, l.2)

/-- An assignment satisfies a renamed CNF formula iff its composition with the renaming satisfies
the original formula. -/
theorem satisfies_relabel (f : ℕ → ℕ) (φ : CNF) (σ : ℕ → Bool) :
    CNF.Satisfies σ (relabel f φ) ↔ CNF.Satisfies (σ ∘ f) φ := by
  simp [relabel, CNF.satisfies_def, CNFClause.satisfies_def]

theorem mem_relabel {f : ℕ → ℕ} {φ : CNF} {c : CNFClause} (hc : c ∈ relabel f φ) {l : ℕ × Bool}
    (hl : l ∈ c) : ∃ c' ∈ φ, ∃ l' ∈ c', l = (f l'.1, l'.2) := by
  simp only [relabel, List.mem_map] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  simp only [List.mem_map] at hl
  obtain ⟨l', hl', rfl⟩ := hl
  exact ⟨c', hc', l', hl', rfl⟩

/-! ### Unfolding `EvalQBF` -/

theorem evalQBF_nil (φ : CNF) (σ : ℕ → Bool) : EvalQBF [] φ σ ↔ CNF.Satisfies σ φ := Iff.rfl

theorem evalQBF_cons_true (v : ℕ) (rest : List (Bool × ℕ)) (φ : CNF) (σ : ℕ → Bool) :
    EvalQBF ((true, v) :: rest) φ σ ↔
      EvalQBF rest φ (Function.update σ v true) ∨ EvalQBF rest φ (Function.update σ v false) :=
  Iff.rfl

theorem evalQBF_cons_false (v : ℕ) (rest : List (Bool × ℕ)) (φ : CNF) (σ : ℕ → Bool) :
    EvalQBF ((false, v) :: rest) φ σ ↔
      EvalQBF rest φ (Function.update σ v true) ∧ EvalQBF rest φ (Function.update σ v false) :=
  Iff.rfl

/-! ### Blocks of quantifiers -/

private theorem agree_update {σ τ : ℕ → Bool} {v : ℕ} {vs : List ℕ}
    (h : ∀ u, u ∉ v :: vs → τ u = σ u) : ∀ u, u ∉ vs → τ u = Function.update σ v (τ v) u := by
  intro u hu
  by_cases huv : u = v
  · subst huv
    simp
  · rw [Function.update_of_ne huv]
    exact h u (by simp [huv, hu])

private theorem agree_of_update {σ τ : ℕ → Bool} {v : ℕ} {vs : List ℕ} {b : Bool}
    (h : ∀ u, u ∉ vs → τ u = Function.update σ v b u) : ∀ u, u ∉ v :: vs → τ u = σ u := by
  intro u hu
  have huv : u ≠ v := fun h' => hu (by simp [h'])
  rw [h u (fun h' => hu (List.mem_cons_of_mem _ h')), Function.update_of_ne huv]

/-- **A block of existential quantifiers.** The quantified formula with prefix
$\exists v_1 \cdots \exists v_k$ followed by $Q$ holds under $\sigma$ iff the formula with prefix
$Q$ holds under some assignment that agrees with $\sigma$ outside $\{v_1, \dots, v_k\}$. -/
theorem evalQBF_exists_append (vs : List ℕ) (rest : List (Bool × ℕ)) (φ : CNF)
    (σ : ℕ → Bool) :
    EvalQBF (vs.map (fun v => (true, v)) ++ rest) φ σ ↔
      ∃ τ : ℕ → Bool, (∀ u, u ∉ vs → τ u = σ u) ∧ EvalQBF rest φ τ := by
  induction vs generalizing σ with
  | nil =>
    refine ⟨fun h => ⟨σ, fun _ _ => rfl, h⟩, ?_⟩
    rintro ⟨τ, hτ, h⟩
    have : τ = σ := funext fun u => hτ u (by simp)
    subst this
    exact h
  | cons v vs ih =>
    rw [List.map_cons, List.cons_append, evalQBF_cons_true, ih, ih]
    constructor
    · rintro (⟨τ, hτ, h⟩ | ⟨τ, hτ, h⟩)
      · exact ⟨τ, agree_of_update hτ, h⟩
      · exact ⟨τ, agree_of_update hτ, h⟩
    · rintro ⟨τ, hτ, h⟩
      have key := agree_update hτ
      cases hb : τ v
      · rw [hb] at key
        exact Or.inr ⟨τ, key, h⟩
      · rw [hb] at key
        exact Or.inl ⟨τ, key, h⟩

/-- **A block of universal quantifiers.** The quantified formula with prefix
$\forall v_1 \cdots \forall v_k$ followed by $Q$ holds under $\sigma$ iff the formula with prefix
$Q$ holds under every assignment that agrees with $\sigma$ outside $\{v_1, \dots, v_k\}$. -/
theorem evalQBF_forall_append (vs : List ℕ) (rest : List (Bool × ℕ)) (φ : CNF)
    (σ : ℕ → Bool) :
    EvalQBF (vs.map (fun v => (false, v)) ++ rest) φ σ ↔
      ∀ τ : ℕ → Bool, (∀ u, u ∉ vs → τ u = σ u) → EvalQBF rest φ τ := by
  induction vs generalizing σ with
  | nil =>
    refine ⟨fun h τ hτ => ?_, fun h => h σ fun _ _ => rfl⟩
    have : τ = σ := funext fun u => hτ u (by simp)
    subst this
    exact h
  | cons v vs ih =>
    rw [List.map_cons, List.cons_append, evalQBF_cons_false, ih, ih]
    constructor
    · rintro ⟨h₁, h₂⟩ τ hτ
      have key := agree_update hτ
      cases hb : τ v
      · rw [hb] at key
        exact h₂ τ key
      · rw [hb] at key
        exact h₁ τ key
    · intro h
      exact ⟨fun τ hτ => h τ (agree_of_update hτ), fun τ hτ => h τ (agree_of_update hτ)⟩

/-! ### Framing -/

/-- **Framing.** If no variable quantified by the prefix $Q$ occurs in the CNF formula $\psi$, then
the quantified formula with prefix $Q$ and matrix $\psi \wedge \varphi$ holds under $\sigma$ iff
$\sigma$ satisfies $\psi$ and the quantified formula with prefix $Q$ and matrix $\varphi$ holds
under $\sigma$. -/
theorem evalQBF_append_frame (pref : List (Bool × ℕ)) {ψ : CNF} (φ : CNF)
    (h : ∀ p ∈ pref, ∀ c ∈ ψ, ∀ l ∈ c, l.1 ≠ p.2) (σ : ℕ → Bool) :
    EvalQBF pref (ψ ++ φ) σ ↔ CNF.Satisfies σ ψ ∧ EvalQBF pref φ σ := by
  induction pref generalizing σ with
  | nil => exact CNF.satisfies_append
  | cons p rest ih =>
    obtain ⟨b, v⟩ := p
    have hv : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ≠ v := h (b, v) (by simp)
    have hrest : ∀ p ∈ rest, ∀ c ∈ ψ, ∀ l ∈ c, l.1 ≠ p.2 :=
      fun p hp => h p (List.mem_cons_of_mem _ hp)
    cases b
    · rw [evalQBF_cons_false, evalQBF_cons_false, ih hrest, ih hrest,
        satisfies_update_of_forall_ne hv, satisfies_update_of_forall_ne hv]
      tauto
    · rw [evalQBF_cons_true, evalQBF_cons_true, ih hrest, ih hrest,
        satisfies_update_of_forall_ne hv, satisfies_update_of_forall_ne hv]
      tauto

end Cslib.Complexity.TQBF
