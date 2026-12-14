/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.Arithmetic
public import CSLibExt.Logics.FirstOrder.GodelNumbering
import CSLibExt.Logics.FirstOrder.DiophantineDefinability
import MathlibExt.NumberTheory.DPRM
import Mathlib.Computability.RE

/-!
# Tarski's undefinability of truth

No arithmetic formula with one free variable defines, in the standard model `ℕ`, the set of
Gödel numbers (`Cslib.Logic.ChurchWanted.codeSentence`) of the true arithmetic sentences.

The proof is the liar argument through a diagonal sentence. For a sentence code `c` and a number
`m`, `existsCode c m` is the code of the sentence `∃ x, x = m ∧ φ(x)`, where `c` is the code of
`φ` (`CSLibExt.Logics.FirstOrder.DiophantineDefinability`). This function is primitive recursive,
so by the Davis–Putnam–Robinson–Matiyasevich theorem
(`MathlibExt.NumberTheory.DPRMWanted.dprm_theorem`) the relation `z = existsCode y y` is defined
in `ℕ` by an existential arithmetic formula. Given a candidate truth definition `τ`, let `δ(y)` be
`∃ z, z = existsCode y y ∧ ¬τ(z)`, let `m` be the code of `δ`, and let `L` be the sentence
`∃ x, x = m ∧ δ(x)`. The code of `L` is `existsCode m m`, so `L` holds in `ℕ` exactly when `τ`
fails at the code of `L`, which contradicts `τ` defining truth.

## References

- A. Tarski, "Der Wahrheitsbegriff in den formalisierten Sprachen", Studia Philosophica 1 (1936),
  261-405.
-/

@[expose] public section

namespace Cslib.Logic.TarskiWanted

open FirstOrder FirstOrder.Language Cslib.Logic.FOL Cslib.Logic.FOL.Arithmetic

private theorem realize_congr_empty (φ : ArithmeticLanguage.BoundedFormula Empty 1)
    (v w : Empty → ℕ) (xs : Fin 1 → ℕ) : φ.Realize v xs ↔ φ.Realize w xs := by
  rw [Subsingleton.elim v w]

/-- The pairs `(y, z)` with `z = existsCode y y`, coded by `Nat.pair`. -/
private def diagGraph : Set ℕ := {x | x.unpair.2 = existsCode x.unpair.1 x.unpair.1}

private theorem dioph_diagGraph : Dioph {v : Unit → ℕ | v () ∈ diagGraph} := by
  refine (MathlibExt.NumberTheory.DPRMWanted.dprm_theorem diagGraph).mp ?_
  refine ComputablePred.to_re (PrimrecPred.computablePred ?_)
  exact Primrec.eq.comp (Primrec.snd.comp Primrec.unpair)
    (primrec_existsCode.comp (Primrec.fst.comp Primrec.unpair) (Primrec.fst.comp Primrec.unpair))

/-! ### Formulas for pairing and the diagonal relation -/

/-- `ltF` holds of `v` when `v 0 < v 1`. -/
private noncomputable def ltF : ArithmeticLanguage.Formula (Fin 3) :=
  Formula.iExs Unit (((addT (Term.var (Sum.inl 0)) (succT (Term.var (Sum.inr ())))).equal
    (Term.var (Sum.inl 1)) : ArithmeticLanguage.Formula (Fin 3 ⊕ Unit)))

private theorem realize_ltF (v : Fin 3 → ℕ) : ltF.Realize v ↔ v 0 < v 1 := by
  simp only [ltF, Formula.realize_iExs, Formula.realize_equal, realize_addT, realize_succT,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨i, hi⟩
    omega
  · intro h
    refine ⟨fun _ => v 1 - v 0 - 1, ?_⟩
    dsimp only
    omega

/-- `pairF` holds of `v` when `v 2 = Nat.pair (v 0) (v 1)`. -/
private noncomputable def pairF : ArithmeticLanguage.Formula (Fin 3) :=
  (ltF ⊓ (Term.var 2).equal (addT (mulT (Term.var 1) (Term.var 1)) (Term.var 0))) ⊔
    (ltF.not ⊓ (Term.var 2).equal
      (addT (addT (mulT (Term.var 0) (Term.var 0)) (Term.var 0)) (Term.var 1)))

private theorem realize_pairF (v : Fin 3 → ℕ) :
    pairF.Realize v ↔ v 2 = Nat.pair (v 0) (v 1) := by
  simp only [pairF, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
    realize_ltF, Formula.realize_equal, realize_addT, realize_mulT, Term.realize_var, Nat.pair]
  split_ifs with h <;> simp [h]

/-- A formula defining `diagGraph` in `ℕ`. -/
private noncomputable def diagGraphF : ArithmeticLanguage.Formula Unit :=
  Classical.choose (exists_formula_of_dioph dioph_diagGraph)

private theorem realize_diagGraphF (x : ℕ) :
    diagGraphF.Realize (fun _ => x) ↔ x ∈ diagGraph :=
  (Classical.choose_spec (exists_formula_of_dioph dioph_diagGraph)).1 x

/-- `diagF` holds of `v` when `v 1 = existsCode (v 0) (v 0)`. -/
private noncomputable def diagF : ArithmeticLanguage.Formula (Fin 2) :=
  Formula.iExs Unit (pairF.relabel ![Sum.inl 0, Sum.inl 1, Sum.inr ()] ⊓
    diagGraphF.relabel fun _ => Sum.inr ())

private theorem realize_diagF (v : Fin 2 → ℕ) :
    diagF.Realize v ↔ v 1 = existsCode (v 0) (v 0) := by
  simp only [diagF, Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel]
  constructor
  · rintro ⟨i, hp, hd⟩
    rw [realize_pairF] at hp
    change i () = Nat.pair (v 0) (v 1) at hp
    change diagGraphF.Realize (fun _ => i ()) at hd
    have hd' := (realize_diagGraphF (i ())).mp hd
    rw [hp] at hd'
    simpa [diagGraph] using hd'
  · intro h
    refine ⟨fun _ => Nat.pair (v 0) (v 1), ?_, ?_⟩
    · rw [realize_pairF]
      rfl
    · have : Nat.pair (v 0) (v 1) ∈ diagGraph := by simpa [diagGraph] using h
      exact (realize_diagGraphF _).mpr this

/-- The formula `τ`, with its bound variable made the free variable `0`. -/
private def freeF (τ : ArithmeticLanguage.BoundedFormula Empty 1) :
    ArithmeticLanguage.Formula (Fin 1) :=
  τ.toFormula.relabel (Sum.elim Empty.elim id)

private theorem realize_freeF (τ : ArithmeticLanguage.BoundedFormula Empty 1)
    (v : Empty → ℕ) (x : ℕ) :
    (freeF τ).Realize (fun _ => x) ↔ τ.Realize v (fun _ => x) := by
  rw [freeF, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  refine iff_of_eq (congrArg₂ _ (Subsingleton.elim _ _) ?_)
  funext i
  rfl

/-- The diagonal formula `δ(y) = ∃ z, z = existsCode y y ∧ ¬τ(z)`. -/
private noncomputable def deltaF (τ : ArithmeticLanguage.BoundedFormula Empty 1) :
    ArithmeticLanguage.BoundedFormula Empty 1 :=
  BoundedFormula.relabel Sum.inr (Formula.iExs Unit (diagF.relabel ![Sum.inl 0, Sum.inr ()] ⊓
    ((freeF τ).relabel fun _ => Sum.inr ()).not))

private theorem realize_deltaF (τ : ArithmeticLanguage.BoundedFormula Empty 1)
    (v : Empty → ℕ) (y : ℕ) :
    (deltaF τ).Realize v (fun _ => y) ↔ ¬ τ.Realize v (fun _ => existsCode y y) := by
  rw [deltaF, Formula.realize_relabel_sumInr]
  simp only [Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel,
    Formula.realize_not]
  constructor
  · rintro ⟨i, hd, hτ⟩
    rw [realize_diagF] at hd
    have e0 : (Sum.elim (fun _ : Fin 1 => y) i ∘ ![Sum.inl 0, Sum.inr ()]) 0 = y := rfl
    have e1 : (Sum.elim (fun _ : Fin 1 => y) i ∘ ![Sum.inl 0, Sum.inr ()]) 1 = i () := rfl
    rw [e0, e1] at hd
    have e2 : (Sum.elim (fun _ : Fin 1 => y) i ∘ fun _ : Fin 1 => Sum.inr ()) =
        fun _ => i () := rfl
    rw [e2] at hτ
    rw [← realize_freeF τ v, ← hd]
    exact hτ
  · intro h
    refine ⟨fun _ => existsCode y y, ?_, ?_⟩
    · rw [realize_diagF]
      have e0 : (Sum.elim (fun _ : Fin 1 => y) (fun _ : Unit => existsCode y y) ∘
          ![Sum.inl 0, Sum.inr ()]) 0 = y := rfl
      have e1 : (Sum.elim (fun _ : Fin 1 => y) (fun _ : Unit => existsCode y y) ∘
          ![Sum.inl 0, Sum.inr ()]) 1 = existsCode y y := rfl
      rw [e0, e1]
    · rw [← realize_freeF τ v] at h
      exact h

/-- Tarski's undefinability of truth: no formula `τ` with one free variable defines
truth for arithmetic sentences in the standard model `ℕ`, in the semantic sense that
`τ(⌜σ⌝)` holds in `ℕ` exactly when `σ` holds in `ℕ`, for every sentence `σ`. This is
the standard statement: a merely proof-theoretic version (PA proves every
biconditional `τ(⌜σ⌝) ↔ σ`) would not exclude a semantic truth predicate whose
biconditionals happen not to be provable in PA, so the semantic condition is the
one stated here.
The coding `⌜·⌝` is the concrete effective Gödel numbering
`Cslib.Logic.ChurchWanted.codeSentence` (pairing numbering with disjoint constructor
tags, primitive-recursive and computably decodable by unpairing), not an arbitrary
injective code: injectivity alone does not supply the effective substitution and
diagonal properties the proof needs. The proof goes through the diagonal lemma for
this coding to a liar sentence.
Source: A. Tarski, "Der Wahrheitsbegriff in den formalisierten Sprachen", Studia
Philosophica 1 (1936), 261-405; see also H. Enderton, A Mathematical Introduction to
Logic, 2nd ed., Academic Press, 2001, §3.5, and G. Boolos, J. Burgess, R. Jeffrey,
Computability and Logic, 5th ed., Cambridge University Press, 2007, Chapter 19. -/
public theorem tarski_undefinability_of_truth
    (τ : ArithmeticLanguage.BoundedFormula Empty 1) :
    ¬ ∀ σ : ArithmeticLanguage.Sentence,
      ((ℕ ⊨ instantiate
        (Arithmetic.numeral (Cslib.Logic.ChurchWanted.codeSentence σ)) τ) ↔ (ℕ ⊨ σ)) := by
  intro hτ
  have hL := hτ (existsEq (deltaF τ) (ChurchWanted.codeFormula (deltaF τ)))
  rw [realize_existsEq, realize_numeral, realize_deltaF, codeSentence_existsEq,
    Sentence.Realize, realize_instantiate_formula, realize_numeral] at hL
  exact iff_not_self (hL.trans (not_congr (realize_congr_empty τ _ _ _)))

end Cslib.Logic.TarskiWanted
