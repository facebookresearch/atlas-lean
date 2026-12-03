/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.Computability.Reduce
public import Mathlib.GroupTheory.OrderOfElement
public import MathlibExt.GroupTheory.WordProblemSolvableShared

/-!
# Order and torsion problems of a finitely generated group

The order problem asks for the exact order of the value of a signed word, with `0` encoding
infinite order. The torsion problem only asks whether that order is finite. Both notions of
solvability are invariant under change of finite generators. Computing orders is equivalent to
deciding torsion and solving the word problem: on the finite-order branch, search for the first
positive exponent whose power represents the identity.

## References

* J. McCool, *Unsolvable problems in groups with solvable word problem*, Canadian Journal of
  Mathematics 22 (1970), 836–838, [doi:10.4153/CJM-1970-094-6](https://doi.org/10.4153/CJM-1970-094-6),
  §1, p. 836, for the order problem and its relation to the word problem.
* J. Belk and C. Bleak, *Some undecidability results for asynchronous transducers and the
  Brin–Thompson group 2V*, Trans. Amer. Math. Soc. 369 (2017), 3157–3172,
  [arXiv:1405.0982v1](https://arxiv.org/abs/1405.0982v1), §1, for the torsion problem.
-/

public section

namespace Cslib.Decidability.GroupOrderProblem

open MathlibExt.GroupTheory.WordProblemSolvableShared (WordProblemSolvable)

variable {G : Type*} [Group G] {m n : ℕ}

/-- Signed words on `n` generators. The sign `true` denotes a generator and `false` its inverse. -/
abbrev Word (n : ℕ) := List (Fin n × Bool)

/-- The order of the value of a signed word, using Mathlib's convention that `0` denotes
infinite order. Positive values are the least positive exponents returning to the identity. -/
@[expose] noncomputable def wordOrder (φ : FreeGroup (Fin n) →* G) (w : Word n) : ℕ :=
  orderOf (φ (FreeGroup.mk w))

/-- The order problem for a word evaluation `φ` is solvable when its order function is
computable on signed words. A surjective `φ` describes a finite generating family of `G`. -/
@[expose] def OrderProblemSolvable (φ : FreeGroup (Fin n) →* G) : Prop :=
  Computable (wordOrder φ)

/-- The torsion problem asks whether the value of a signed word has finite order. -/
@[expose] def torsionProblem (φ : FreeGroup (Fin n) →* G) (w : Word n) : Prop :=
  IsOfFinOrder (φ (FreeGroup.mk w))

/-- The torsion problem for `φ` is solvable when a multi-stack Turing machine decides whether
the value of its input word has finite order. -/
@[expose] def TorsionProblemSolvable (φ : FreeGroup (Fin n) →* G) : Prop :=
  TM2Decidable (torsionProblem φ)

/-- A word has nonzero order code exactly when it represents an element of finite order. -/
theorem wordOrder_ne_zero_iff (φ : FreeGroup (Fin n) →* G) (w : Word n) :
    wordOrder φ w ≠ 0 ↔ torsionProblem φ w := by
  exact orderOf_ne_zero_iff

/-- Order code `1` detects the words that represent the identity. -/
theorem wordOrder_eq_one_iff (φ : FreeGroup (Fin n) →* G) (w : Word n) :
    wordOrder φ w = 1 ↔ φ (FreeGroup.mk w) = 1 := by
  exact orderOf_eq_one_iff

private theorem computablePred_eq_nat {α : Type*} [Primcodable α]
    {f : α → ℕ} (hf : Computable f) (k : ℕ) : ComputablePred (fun a ↦ f a = k) := by
  refine ComputablePred.computable_iff.mpr
    ⟨fun a ↦ f a == k, Primrec.beq.to_comp.comp hf (Computable.const k), ?_⟩
  funext a
  simp

/-- A solution of the order problem decides the torsion problem by testing the infinity code. -/
theorem OrderProblemSolvable.torsionProblemSolvable {φ : FreeGroup (Fin n) →* G}
    (h : OrderProblemSolvable φ) : TorsionProblemSolvable φ :=
  tm2Decidable_iff_computablePred.mpr
    ((computablePred_eq_nat h 0).not.of_eq (wordOrder_ne_zero_iff φ))

/-- A solution of the order problem also solves the word problem by testing for order `1`. -/
theorem OrderProblemSolvable.wordProblemSolvable {φ : FreeGroup (Fin n) →* G}
    (h : OrderProblemSolvable φ) : WordProblemSolvable φ :=
  (computablePred_eq_nat h 1).of_eq (wordOrder_eq_one_iff φ)

private theorem primrec_replicate_word :
    Primrec₂ (fun (w : Word n) (k : ℕ) ↦ List.replicate k w) := by
  let step (w : Word n) (p : ℕ × List (Word n)) := w :: p.2
  have hs : Primrec₂ step :=
    Primrec₂.mk (Primrec.list_cons.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
  refine (Primrec.nat_rec (Primrec.const ([] : List (Word n))) hs).of_eq ?_
  intro w k
  induction k with
  | zero => rfl
  | succ k ih => simp [step, List.replicate_succ, ih]

private theorem computablePred_positive_power {φ : FreeGroup (Fin n) →* G}
    (hw : WordProblemSolvable φ) :
    ComputablePred (fun p : Word n × ℕ ↦ φ (FreeGroup.mk p.1) ^ (p.2 + 1) = 1) := by
  let f (p : Word n × ℕ) := (List.replicate (p.2 + 1) p.1).flatten
  have hf : Computable f :=
    (Primrec.list_flatten.comp
      (primrec_replicate_word.comp Primrec.fst (Primrec.succ.comp Primrec.snd))).to_comp
  exact hw.computable_of_manyOneReducible ⟨f, hf, fun p ↦ by
    change φ (FreeGroup.mk p.1) ^ (p.2 + 1) = 1 ↔ φ (FreeGroup.mk (f p)) = 1
    simp only [← map_pow, FreeGroup.pow_mk, f]⟩

/-- A torsion decider and a word-problem decider suffice to compute exact orders. Search
for a positive power returning to the identity only in the finite-order case. -/
theorem TorsionProblemSolvable.orderProblemSolvable {φ : FreeGroup (Fin n) →* G}
    (ht : TorsionProblemSolvable φ) (hw : WordProblemSolvable φ) : OrderProblemSolvable φ := by
  classical
  have hfinite : ComputablePred (torsionProblem φ) := tm2Decidable_iff_computablePred.mp ht
  have hpow := computablePred_positive_power hw
  let P (w : Word n) (k : ℕ) : Prop :=
    ¬ torsionProblem φ w ∨ φ (FreeGroup.mk w) ^ (k + 1) = 1
  have hP : ComputablePred (fun p : Word n × ℕ ↦ P p.1 p.2) := by
    refine ComputablePred.computable_iff.mpr ⟨fun p ↦
      cond (decide (torsionProblem φ p.1))
        (decide (φ (FreeGroup.mk p.1) ^ (p.2 + 1) = 1)) true,
      ((hfinite.decide).comp Computable.fst).cond hpow.decide (Computable.const true), ?_⟩
    funext p
    apply propext
    by_cases h : torsionProblem φ p.1 <;> simp [P, h]
  have htest (w : Word n) (h : torsionProblem φ w) : P w (wordOrder φ w - 1) := by
    have ho : 0 < wordOrder φ w := h.orderOf_pos
    right
    rw [Nat.sub_add_cancel ho]
    exact pow_orderOf_eq_one _
  have hex (w : Word n) : ∃ k, P w k := by
    by_cases h : torsionProblem φ w
    · exact ⟨_, htest w h⟩
    · exact ⟨0, Or.inl h⟩
  have hc : Computable (fun w ↦ if torsionProblem φ w then Nat.find (hex w) + 1 else 0) := by
    simpa only [Bool.cond_decide] using
      hfinite.decide.cond (Computable.succ.comp (Computable.find hP hex)) (Computable.const 0)
  refine hc.of_eq fun w ↦ ?_
  by_cases h : torsionProblem φ w
  · rw [ite_eq_left h]
    have hle := Nat.find_min' (hex w) (htest w h)
    have ho : 0 < wordOrder φ w := h.orderOf_pos
    have hp := (Nat.find_spec (hex w)).resolve_left (fun hn ↦ hn h)
    exact le_antisymm (by omega) (orderOf_le_of_pow_eq_one (Nat.succ_pos _) hp)
  · exact (ite_eq_right h).trans (orderOf_eq_zero h).symm

/-- The order problem is solvable exactly when both torsion and the word problem are decidable. -/
theorem orderProblemSolvable_iff_torsion_and_word (φ : FreeGroup (Fin n) →* G) :
    OrderProblemSolvable φ ↔ TorsionProblemSolvable φ ∧ WordProblemSolvable φ :=
  ⟨fun h ↦ ⟨h.torsionProblemSolvable, h.wordProblemSolvable⟩,
    fun h ↦ h.1.orderProblemSolvable h.2⟩

private theorem exists_word_translation (φ : FreeGroup (Fin m) →* G)
    {ψ : FreeGroup (Fin n) →* G} (hψ : Function.Surjective ψ) :
    ∃ trans : Word m → Word n, Computable trans ∧
      ∀ w, ψ (FreeGroup.mk (trans w)) = φ (FreeGroup.mk w) := by
  have repr (i : Fin m) : ∃ w : Word n, ψ (FreeGroup.mk w) = φ (FreeGroup.of i) := by
    obtain ⟨v, hv⟩ := hψ (φ (FreeGroup.of i))
    induction v using Quot.ind with
    | mk w => exact ⟨w, hv⟩
  choose images himages using repr
  let letter (a : Fin m × Bool) : Word n :=
    cond a.2 (images a.1) (FreeGroup.invRev (images a.1))
  refine ⟨fun w ↦ (w.map letter).flatten,
    (Primrec.list_flatten.comp (Primrec.list_map Primrec.id
      (Primrec₂.mk ((Primrec.dom_finite letter).comp Primrec.snd)))).to_comp, ?_⟩
  have he (a : Fin m × Bool) : ψ (FreeGroup.mk (letter a)) = φ (FreeGroup.mk [a]) := by
    obtain ⟨i, b⟩ := a
    cases b
    · simp [letter, ← FreeGroup.inv_mk, FreeGroup.mk_eq_inv_of, himages]
    · simp [letter, FreeGroup.mk_eq_of, himages]
  intro w
  induction w with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons a w ih =>
    change ψ (FreeGroup.mk (letter a ++ (w.map letter).flatten)) = φ (FreeGroup.mk ([a] ++ w))
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul, he, ih]

private theorem order_transfer (φ : FreeGroup (Fin m) →* G) {ψ : FreeGroup (Fin n) →* G}
    (hψ : Function.Surjective ψ) (h : OrderProblemSolvable ψ) : OrderProblemSolvable φ := by
  obtain ⟨f, hf, he⟩ := exists_word_translation φ hψ
  exact h.comp hf |>.of_eq fun w ↦ congrArg orderOf (he w)

private theorem torsion_transfer (φ : FreeGroup (Fin m) →* G) {ψ : FreeGroup (Fin n) →* G}
    (hψ : Function.Surjective ψ) (h : TorsionProblemSolvable ψ) : TorsionProblemSolvable φ := by
  obtain ⟨f, hf, he⟩ := exists_word_translation φ hψ
  refine tm2Decidable_iff_computablePred.mpr
    ((tm2Decidable_iff_computablePred.mp h).computable_of_manyOneReducible ⟨f, hf, fun w ↦ ?_⟩)
  simp only [torsionProblem, he]

/-- Computing element orders does not depend on which finite generating alphabet is used. -/
theorem orderProblemSolvable_iff (φ : FreeGroup (Fin m) →* G) (ψ : FreeGroup (Fin n) →* G)
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) :
    OrderProblemSolvable φ ↔ OrderProblemSolvable ψ :=
  ⟨order_transfer ψ hφ, order_transfer φ hψ⟩

/-- Deciding torsion does not depend on which finite generating alphabet is used. -/
theorem torsionProblemSolvable_iff (φ : FreeGroup (Fin m) →* G) (ψ : FreeGroup (Fin n) →* G)
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) :
    TorsionProblemSolvable φ ↔ TorsionProblemSolvable ψ :=
  ⟨torsion_transfer ψ hφ, torsion_transfer φ hψ⟩

end Cslib.Decidability.GroupOrderProblem
