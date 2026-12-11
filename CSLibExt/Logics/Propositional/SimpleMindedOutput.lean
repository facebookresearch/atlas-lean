/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.NaturalDeduction.Completeness

/-!
# Simple-minded input/output logic

A norm is a pair, not a material implication: its body is tested against the input and its
head contributes to the output. We identify the resulting semantic operation with derivation
using strengthening of inputs, conjunction of outputs, and weakening of outputs.

Source: D. Makinson and L. van der Torre, *Input/output logics*, Journal of Philosophical Logic
29 (2000), §§3.1–3.2, Observation 1, DOI: 10.1023/A:1004748624537.
-/

@[expose] public section

namespace Cslib.Logic.LegacyPL.InputOutput

variable {Atom : Type*} [Bot Atom]

/-- **Classical consequence.** A formula `x` belongs to `consequence A` exactly when it is true
under every Boolean valuation that makes every formula in `A` true and makes `⊥` false. -/
def consequence (A : Set (Proposition Atom)) : Set (Proposition Atom) :=
  {x | ∀ v : Atom → Bool, v ⊥ = false → (∀ a ∈ A, a.evalBool v = true) → x.evalBool v = true}

/-- **Simple-minded output.** For norms `G` and inputs `A`, this is `Cn(G(Cn(A)))`: the classical
consequences of the heads `x` of pairs `(a, x) ∈ G` whose bodies `a` belong to `consequence A`. -/
def simpleOutput (G : Set (Proposition Atom × Proposition Atom)) (A : Set (Proposition Atom)) :
    Set (Proposition Atom) := consequence {x | ∃ a ∈ consequence A, (a, x) ∈ G}

/-- **Derivable input/output pairs.** This is the least relation containing the pairs of `G` and
`(⊤, ⊤)` and closed under three rules. SI takes `(a, x)` to `(b, x)` if `b` entails `a`.
AND takes `(a, x)` and `(a, y)` to `(a, x ∧ y)`. WO takes `(a, x)` to `(a, y)` if `x` entails
`y`. Here entailment is classical consequence from the singleton premise. -/
inductive Deriv (G : Set (Proposition Atom × Proposition Atom)) :
    Proposition Atom → Proposition Atom → Prop where
  | norm {a x} : (a, x) ∈ G → Deriv G a x
  | taut : Deriv G ⊤ ⊤
  | si {a b x} : Deriv G a x → a ∈ consequence {b} → Deriv G b x
  | conj {a x y} : Deriv G a x → Deriv G a y → Deriv G a (.and x y)
  | wo {a x y} : Deriv G a x → y ∈ consequence {x} → Deriv G a y

/-- **Finite input conjunction.** The list `[a₁, …, aₙ]` gives the right-associated formula
`a₁ ∧ (a₂ ∧ ⋯ ∧ (aₙ ∧ ⊤))`; the empty list gives `⊤`. -/
def conjoin (l : List (Proposition Atom)) : Proposition Atom := l.foldr .and ⊤

/-- **Derivable output from a set.** A formula `x` belongs to `derivableOutput G A` if there is
a finite list `l` of members of `A` such that `Deriv G (conjoin l) x`. The list may be empty. -/
def derivableOutput (G : Set (Proposition Atom × Proposition Atom)) (A : Set (Proposition Atom)) :
    Set (Proposition Atom) := {x | ∃ l : List (Proposition Atom), (∀ a ∈ l, a ∈ A) ∧
      Deriv G (conjoin l) x}

private theorem top_true (v : Atom → Bool) : (⊤ : Proposition Atom).evalBool v = true := by
  change (!v default || v default) = true
  cases v default <;> rfl

private theorem eval_conjoin (v : Atom → Bool) (l : List (Proposition Atom)) :
    (conjoin l).evalBool v = true ↔ ∀ a ∈ l, a.evalBool v = true := by
  induction l with
  | nil => simp [conjoin, top_true]
  | cons a l ih =>
    change ((a.evalBool v && (conjoin l).evalBool v) = true) ↔ _
    simp [ih]

private theorem of_single {a b : Proposition Atom}
    (h : ∀ v : Atom → Bool, v ⊥ = false → a.evalBool v = true → b.evalBool v = true) :
    b ∈ consequence {a} := fun v hv ha ↦ h v hv (ha a rfl)

private theorem use_single {a b : Proposition Atom} (h : b ∈ consequence {a})
    (v : Atom → Bool) (hv : v ⊥ = false) (ha : a.evalBool v = true) : b.evalBool v = true :=
  h v hv (by simpa using ha)

private theorem finite_support {S : Set (Proposition Atom)} {x : Proposition Atom}
    (hx : x ∈ consequence S) : ∃ l : List (Proposition Atom),
    (∀ a ∈ l, a ∈ S) ∧ x ∈ consequence {conjoin l} := by
  classical
  have hn : ¬ BoolSatisfiable (insert x.neg S) := by
    rintro ⟨v, hv, h⟩
    have ht := hx v hv fun a ha ↦ h a (Set.mem_insert_of_mem _ ha)
    have hf := h x.neg (Set.mem_insert _ _)
    change (!x.evalBool v || v ⊥) = true at hf
    simp [hv, ht] at hf
  rw [boolSatisfiable_iff_forall_finset] at hn
  push Not at hn
  obtain ⟨F, hF, hbad⟩ := hn
  let l := (F.filter (· ∈ S)).toList
  refine ⟨l, ?_, of_single ?_⟩
  · simp [l]
  · intro v hv hl
    by_contra hxv
    apply hbad
    refine ⟨v, hv, fun a ha ↦ ?_⟩
    rcases hF ha with rfl | has
    · change (!x.evalBool v || v ⊥) = true
      simp [hv, Bool.eq_false_iff.mpr hxv]
    · exact (eval_conjoin v l).mp hl a (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨ha, has⟩))

private theorem sound_pair {G : Set (Proposition Atom × Proposition Atom)}
    {A : Set (Proposition Atom)} {a x : Proposition Atom} (d : Deriv G a x) :
    a ∈ consequence A → x ∈ simpleOutput G A := by
  induction d with
  | norm h => exact fun ha v _ heads ↦ heads _ ⟨_, ha, h⟩
  | taut => exact fun _ v _ _ ↦ top_true v
  | si _ h ih => exact fun hb ↦ ih fun v hv H ↦ use_single h v hv (hb v hv H)
  | conj _ _ ih₁ ih₂ =>
    intro ha v hv H
    exact Bool.and_eq_true_iff.mpr ⟨ih₁ ha v hv H, ih₂ ha v hv H⟩
  | wo _ h ih => exact fun ha v hv H ↦ use_single h v hv (ih ha v hv H)

private theorem derivable_conj {G : Set (Proposition Atom × Proposition Atom)}
    {A : Set (Proposition Atom)} {x y : Proposition Atom}
    (hx : x ∈ derivableOutput G A) (hy : y ∈ derivableOutput G A) :
    Proposition.and x y ∈ derivableOutput G A := by
  obtain ⟨l, hl, dx⟩ := hx
  obtain ⟨k, hk, dy⟩ := hy
  refine ⟨l ++ k, ?_, .conj (.si dx (of_single ?_)) (.si dy (of_single ?_))⟩
  · intro a ha
    exact (List.mem_append.mp ha).elim (hl a) (hk a)
  · exact fun v _ h ↦ (eval_conjoin v l).2 fun a ha ↦
      (eval_conjoin v (l ++ k)).1 h a (List.mem_append_left _ ha)
  · exact fun v _ h ↦ (eval_conjoin v k).2 fun a ha ↦
      (eval_conjoin v (l ++ k)).1 h a (List.mem_append_right _ ha)

/-- **Rule characterization of simple-minded output** (Makinson and van der Torre, Observation 1).
For every generating set `G` and input set `A`, `simpleOutput G A = derivableOutput G A`: the
semantic output consists exactly of the formulas obtained by SI, AND and WO. -/
theorem simpleOutput_eq_derivableOutput (G : Set (Proposition Atom × Proposition Atom))
    (A : Set (Proposition Atom)) : simpleOutput G A = derivableOutput G A := by
  ext x
  constructor
  · intro hx
    obtain ⟨l, hl, hcon⟩ := finite_support hx
    have heads (y) (hy : ∃ a ∈ consequence A, (a, y) ∈ G) : y ∈ derivableOutput G A := by
      obtain ⟨a, ha, hG⟩ := hy
      obtain ⟨k, hk, hka⟩ := finite_support ha
      exact ⟨k, hk, .si (.norm hG) hka⟩
    have combine (k : List (Proposition Atom)) (H : ∀ a ∈ k, a ∈ derivableOutput G A) :
        conjoin k ∈ derivableOutput G A := by
      induction k with
      | nil => exact ⟨[], by simp, .taut⟩
      | cons a k ih =>
        exact derivable_conj (H a (by simp)) (ih fun b hb ↦ H b (by simp [hb]))
    obtain ⟨k, hk, d⟩ := combine l fun a ha ↦ heads a (hl a ha)
    exact ⟨k, hk, .wo d hcon⟩
  · rintro ⟨l, hl, d⟩
    exact sound_pair d fun v _ H ↦ (eval_conjoin v l).2 fun a ha ↦ H a (hl a ha)

end Cslib.Logic.LegacyPL.InputOutput
