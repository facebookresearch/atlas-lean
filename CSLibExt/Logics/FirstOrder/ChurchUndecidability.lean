/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.GodelNumbering
public import CSLibExt.Logics.FirstOrder.Arithmetic
public import Mathlib.Computability.RE
import CSLibExt.Logics.FirstOrder.DiophantineDefinability
import MathlibExt.NumberTheory.DPRM
import Mathlib.Computability.Halting

/-!
# Church's theorem

The set of Gödel numbers (`Cslib.Logic.ChurchWanted.codeSentence`) of the valid sentences of
first-order arithmetic is not computable.

The halting set `K` of codes of programs that halt on input `0` is recursively enumerable but not
computable. By the Davis–Putnam–Robinson–Matiyasevich theorem it is Diophantine, so an
arithmetic formula `ψ(x) = ∃ y⃗, t₁(x, y⃗) = t₂(x, y⃗)` defines it in `ℕ`, and every model of the
recursion axioms of Robinson's Q for addition and multiplication satisfies `ψ(n̄)` for each
`n ∈ K` (`Cslib.Logic.FOL.Arithmetic.exists_formula_of_dioph`). Let `χ(n)` be the sentence
`Q₃ → Q₄ → Q₅ → Q₆ → ∃ x, x = n̄ ∧ ψ(x)`. If `n ∈ K`, then `χ(n)` holds in every structure; if
`χ(n)` is valid, it holds in `ℕ`, which satisfies Q, so `n ∈ K`. The code of `χ(n)` is a
primitive recursive function of `n` and the numbering is injective, so a decision procedure for
validity would decide `K`.
-/

@[expose] public section

namespace Cslib.Logic.ChurchWanted

open FirstOrder FirstOrder.Language Cslib.Logic.FOL Cslib.Logic.FOL.Arithmetic

/-- The codes of the programs that halt on input `0`. -/
private def haltSet : Set ℕ := {m | ((Denumerable.ofNat Nat.Partrec.Code m).eval 0).Dom}

private theorem re_haltSet : REPred (· ∈ haltSet) := by
  have h := ComputablePred.halting_problem_re 0
  unfold REPred at h ⊢
  exact h.comp (Computable.ofNat Nat.Partrec.Code)

private theorem computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a => p (f a) := by
  obtain ⟨_, h⟩ := hp
  exact ⟨fun a => inferInstance, h.comp hf⟩

private theorem computablePred_congr {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (h : ∀ a, p a ↔ q a) : ComputablePred q := by
  have : p = q := funext fun a => propext (h a)
  exact this ▸ hp

private theorem not_computable_haltSet : ¬ ComputablePred (· ∈ haltSet) := by
  intro h
  apply ComputablePred.halting_problem 0
  refine computablePred_congr (computablePred_comp h Computable.encode) fun c => ?_
  simp [haltSet, Denumerable.ofNat_encode]

/-- Church's theorem: validity of first-order sentences in the language of arithmetic is
undecidable. The set of Gödel codes of valid sentences is not computable: there is no
computable predicate on `ℕ` that holds exactly on the codes of sentences true in every
structure. The statement is a `ComputablePred` over `ℕ` via the explicit Gödel numbering
`codeSentence`: a bare `¬ ∃ dec : Sentence → Bool` would be false, since classical
choice supplies a characteristic function for every predicate. Validity is quantified
over structures in `Type` only; this is no restriction, since a sentence failing in some
model fails in a countable model by downward Löwenheim–Skolem.
Source: A. Church, "A Note on the Entscheidungsproblem", Journal of Symbolic Logic 1
(1936), 40-41; see also H. Enderton, A Mathematical Introduction to Logic, 2nd ed.,
Academic Press, 2001, §3.5, and M. Sipser, Introduction to the Theory of Computation,
3rd ed., Cengage, 2013, §6.3 (the Entscheidungsproblem). -/
public theorem church_fol_validity_undecidable :
    ¬ ComputablePred (fun n : ℕ => ∃ φ : ArithmeticLanguage.Sentence,
      codeSentence φ = n ∧ ∀ (M : Type) [ArithmeticLanguage.Structure M], (M ⊨ φ)) := by
  intro hdec
  obtain ⟨ψ, hψ, hψM⟩ := exists_formula_of_dioph
    ((MathlibExt.NumberTheory.DPRMWanted.dprm_theorem haltSet).mp re_haltSet)
  let δ : ArithmeticLanguage.BoundedFormula Empty 1 :=
    BoundedFormula.relabel Sum.inr (ψ.relabel fun _ : Unit => (0 : Fin 1))
  have hδ (M : Type) [ArithmeticLanguage.Structure M] (v : Empty → M) (y : M) :
      δ.Realize v (fun _ => y) ↔ ψ.Realize (fun _ => y) := by
    simp only [δ]
    rw [Formula.realize_relabel_sumInr, Formula.realize_relabel]
    rfl
  let χ : ℕ → ArithmeticLanguage.Sentence := fun m =>
    qAxiomThree.imp (qAxiomFour.imp (qAxiomFive.imp (qAxiomSix.imp (existsEq δ m))))
  have hQ (σ : ArithmeticLanguage.Sentence) (hσ : σ ∈ Arithmetic.QTheory) : ℕ ⊨ σ :=
    nat_models_Q σ hσ
  have hval (m : ℕ) :
      (∀ (M : Type) [ArithmeticLanguage.Structure M], (M ⊨ χ m)) ↔ m ∈ haltSet := by
    constructor
    · intro h
      have hN := h ℕ
      simp only [χ, Sentence.realize_imp] at hN
      have hE := hN (hQ _ (by simp [QTheory])) (hQ _ (by simp [QTheory]))
        (hQ _ (by simp [QTheory])) (hQ _ (by simp [QTheory]))
      rw [realize_existsEq, realize_numeral, hδ] at hE
      exact (hψ m).mp hE
    · intro hm M _
      simp only [χ, Sentence.realize_imp]
      intro h3 h4 h5 h6
      rw [realize_existsEq, hδ]
      exact hψM M h3 h4 h5 h6 m hm
  have hcode (m : ℕ) : codeSentence (χ m) =
      Nat.pair 2 (Nat.pair (codeFormula qAxiomThree) (Nat.pair 2 (Nat.pair
        (codeFormula qAxiomFour) (Nat.pair 2 (Nat.pair (codeFormula qAxiomFive) (Nat.pair 2
          (Nat.pair (codeFormula qAxiomSix) (existsCode (codeFormula δ) m)))))))) := by
    have he : codeFormula (existsEq δ m) = existsCode (codeFormula δ) m :=
      codeSentence_existsEq δ m
    simp only [χ, codeSentence, codeFormula, he]
  have hcomp : Computable fun m => codeSentence (χ m) := by
    have P := Primrec₂.natPair
    have c : ∀ k : ℕ, Primrec fun _ : ℕ => k := fun k => Primrec.const k
    refine Primrec.to_comp (Primrec.of_eq ?_ fun m => (hcode m).symm)
    exact P.comp (c 2) <| P.comp (c _) <| P.comp (c 2) <| P.comp (c _) <| P.comp (c 2) <|
      P.comp (c _) <| P.comp (c 2) <| P.comp (c _) <|
        primrec_existsCode.comp (c _) Primrec.id
  apply not_computable_haltSet
  refine computablePred_congr (computablePred_comp hdec hcomp) fun m => ?_
  constructor
  · rintro ⟨φ, hφ, hv⟩
    rw [codeSentence_injective hφ] at hv
    exact (hval m).mp hv
  · intro hm
    exact ⟨χ m, rfl, (hval m).mpr hm⟩

end Cslib.Logic.ChurchWanted
