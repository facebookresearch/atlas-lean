/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.PositiveFO

/-!
# Positive first-order logic on finite words
-/

@[expose] public section

namespace Cslib.Logic.FOPlusMonotoneWanted

open Cslib.Logic.PositiveFO

open Cslib.Logic.FOL FirstOrder.Language

variable {A : Type*} [PartialOrder A]

private theorem monoRealize {u w : List A} (h : u.length = w.length)
    (letters : ∀ i, u.get i ≤ w.get (Fin.cast h i)) {n : ℕ} (φ : FOPlus A n)
    (v : Fin n → Fin u.length) (v' : Fin n → Fin w.length)
    (same : ∀ i, (v i).val = (v' i).val) : φ.Realize u v → φ.Realize w v' := by
  induction φ with
  | up a x =>
    intro ha
    exact le_trans ha ((Fin.ext (same x) : Fin.cast h (v x) = v' x) ▸ letters (v x))
  | le x y => change (v x).val ≤ (v y).val → (v' x).val ≤ (v' y).val; simp [same]
  | lt x y => change (v x).val < (v y).val → (v' x).val < (v' y).val; simp [same]
  | or φ ψ ih jh => exact Or.imp (ih _ _ same) (jh _ _ same)
  | and φ ψ ih jh => exact And.imp (ih _ _ same) (jh _ _ same)
  | ex φ ih =>
    rintro ⟨i, hi⟩
    exact ⟨Fin.cast h i, ih _ _ (Fin.cases rfl same) hi⟩
  | all φ ih =>
    intro hall i
    exact ih _ _ (Fin.cases rfl same) (hall (Fin.cast h.symm i))

-- FO⁺ numbers a new bound variable first, whereas bounded first-order formulas number it last.
private def extendRenaming {n k : ℕ} (f : Fin n → Fin k) : Fin (n + 1) → Fin (k + 1) :=
  Fin.cons (Fin.last k) (Fin.castSucc ∘ f)

private theorem snoc_extend {n k : ℕ} {X : Type*} (f : Fin n → Fin k) (v : Fin k → X) (x : X) :
    Fin.snoc v x ∘ extendRenaming f = Fin.cons x (v ∘ f) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [extendRenaming]

private noncomputable def translate [Finite A] {n : ℕ} (φ : FOPlus A n) {k : ℕ}
    (f : Fin n → Fin k) : (orderWordLanguage A).BoundedFormula Empty k :=
  match φ with
  | .up a x => BoundedFormula.iSup fun b : {b : A // a ≤ b} =>
      (orderWordLetter b.val).boundedFormula₁ (.var (.inr (f x)))
  | .le x y => ((orderWordLt (A := A)).boundedFormula₂ (.var (.inr (f x))) (.var (.inr (f y)))) ⊔
      (Term.var (.inr (f x))).bdEqual (.var (.inr (f y)))
  | .lt x y => (orderWordLt (A := A)).boundedFormula₂ (.var (.inr (f x))) (.var (.inr (f y)))
  | .or φ ψ => translate φ f ⊔ translate ψ f
  | .and φ ψ => translate φ f ⊓ translate ψ f
  | .ex φ => (translate φ (extendRenaming f)).ex
  | .all φ => (translate φ (extendRenaming f)).all

private theorem translate_correct [Finite A] (w : List A) {n : ℕ} (φ : FOPlus A n)
    {k : ℕ} (f : Fin n → Fin k) (v : Fin k → Fin w.length) :
    letI := finWordStructure w
    (translate φ f).Realize Empty.elim v ↔ φ.Realize w (v ∘ f) := by
  let _ := finWordStructure w
  induction φ generalizing k with
  | up a x =>
    simp only [translate, BoundedFormula.realize_iSup, BoundedFormula.realize_rel₁,
      Term.realize_var, Sum.elim_inr]
    change (∃ b : {b : A // a ≤ b}, w.get (v (f x)) = b.val) ↔ a ≤ w.get (v (f x))
    exact ⟨fun ⟨b, hb⟩ => hb ▸ b.property, fun hb => ⟨⟨_, hb⟩, rfl⟩⟩
  | le x y =>
    simp only [translate, BoundedFormula.realize_sup, BoundedFormula.realize_rel₂,
      BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr]
    exact le_iff_lt_or_eq.symm
  | lt x y => rfl
  | or φ ψ ih jh => simp [translate, FOPlus.Realize, ih, jh]
  | and φ ψ ih jh => simp [translate, FOPlus.Realize, ih, jh]
  | ex φ ih => simp [translate, FOPlus.Realize, ih, snoc_extend]
  | all φ ih => simp [translate, FOPlus.Realize, ih, snoc_extend]

/-- **Positive first-order definability.** Over a finite partially ordered alphabet, every language
defined by a positive first-order sentence is closed under pointwise increases of letters and
is definable by a first-order sentence using order and exact-letter tests.

Source: D. Kuperberg, *Positive First-order Logic on Words and Graphs*, Logical Methods in
Computer Science 19(3) (2023), paper 7,
[doi:10.46298/lmcs-19(3:7)2023](https://doi.org/10.46298/lmcs-19(3:7)2023), numbering of
[arXiv:2201.11619v5](https://arxiv.org/abs/2201.11619v5): Section 2 (ordered alphabets, monotone
languages), Section 3.1 (syntax and semantics of $\mathrm{FO}^+$), Lemma 3.5 in Section 3.2
(monotonicity of $\mathrm{FO}^+$-definable languages) and Section 1 (first-order definability). -/
theorem foPlus_definable_monotone {A : Type*} [PartialOrder A] [Finite A]
    (L : Language A) (hL : IsFOPlusDefinable L) : IsMonotone L ∧ IsFODefinable L := by
  obtain ⟨φ, rfl⟩ := hL
  constructor
  · rintro u w hu ⟨h, letters⟩
    exact monoRealize h letters φ _ _ (fun i => Fin.elim0 i) hu
  · refine ⟨translate φ (id : Fin 0 → Fin 0), ?_⟩
    ext w
    let _ := finWordStructure w
    change φ.Realize w Fin.elim0 ↔ (translate φ id).Realize default default
    have he : (Empty.elim : Empty → Fin w.length) = default := Subsingleton.elim _ _
    have hf : (Fin.elim0 : Fin 0 → Fin w.length) = default := Subsingleton.elim _ _
    simpa only [Function.comp_id, ← he, ← hf] using (translate_correct w φ id Fin.elim0).symm

end Cslib.Logic.FOPlusMonotoneWanted
