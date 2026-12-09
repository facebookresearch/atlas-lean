/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.ModelTheory.ScalarPresburger

/-! # Presburger arithmetic with scalar multiplications -/

@[expose] public section

namespace MathlibExt.Logic.ScalarPresburgerArithmeticWanted

open FirstOrder FirstOrder.ScalarPresburger

/-- The function symbols are binary addition and unary multiplication by the fixed scalar α. -/
inductive RealFunction : ℕ → Type
  | add : RealFunction 2
  | scalar : RealFunction 1

/-- Strict order and the predicate for integers in the real scalar Presburger language. -/
inductive RealRelation : ℕ → Type
  | lt : RealRelation 2
  | integer : RealRelation 1

/-- The language of `(ℝ, <, +, ℤ, x ↦ α * x)`. -/
def realLanguage : FirstOrder.Language where
  Functions := RealFunction
  Relations := RealRelation

/-- Interpret scalar multiplication by `α` and the integer predicate on the reals. -/
@[instance_reducible]
def realStructure (α : ℝ) : realLanguage.Structure ℝ where
  funMap
    | .add, x => x 0 + x 1
    | .scalar, x => α * x 0
  RelMap
    | .lt, x => x 0 < x 1
    | .integer, x => ∃ z : ℤ, (z : ℝ) = x 0

/-- An `∃ᵏ∀ᵏ∃ᵏ∀ᵏ` sentence with the given Boolean matrix. -/
def fourBlockSentence (C : Type) (k : ℕ) (p : Matrix C (0 + k + k + k + k)) : Sentence C where
  formula := .block ⟨.ex, k⟩ (.block ⟨.all, k⟩ (.block ⟨.ex, k⟩
    (.block ⟨.all, k⟩ (.matrix p))))
  alternating := by simp [Prenex.prefix, List.isChain_cons_cons]

/-- Extend an affine-inequality translation through the Boolean connectives. -/
def matrixToReal (α : ℝ)
    (atom : ∀ n : ℕ, Affine (Algebra.adjoin ℤ {α}) n → realLanguage.Formula (Fin n))
    {n : ℕ} : Matrix (Algebra.adjoin ℤ {α}) n → realLanguage.Formula (Fin n)
  | .leZero f => atom n f
  | .neg p => (matrixToReal α atom p).not
  | .conj p q => matrixToReal α atom p ⊓ matrixToReal α atom q

/-- Translate blocks into real quantifiers restricted to integer tuples. -/
noncomputable def prenexToReal (α : ℝ)
    (atom : ∀ n : ℕ, Affine (Algebra.adjoin ℤ {α}) n → realLanguage.Formula (Fin n)) :
    {n : ℕ} → Prenex (Algebra.adjoin ℤ {α}) n → realLanguage.Formula (Fin n)
  | _, .matrix p => matrixToReal α atom p
  | n, .block b p =>
    let body := (prenexToReal α atom p).relabel
      (finSumFinEquiv.symm : Fin (n + b.width) ≃ Fin n ⊕ Fin b.width)
    let guard : realLanguage.Formula (Fin n ⊕ Fin b.width) :=
      Language.Formula.iInf fun i : Fin b.width =>
        Language.Relations.formula₁ (L := realLanguage) RealRelation.integer
          (Language.Term.var (.inr i))
    match b.quantifier with
    | .all => (guard.imp body).iAlls (Fin b.width)
    | .ex => (guard ⊓ body).iExs (Fin b.width)

/-- Close the real translation of a scalar Presburger sentence. -/
noncomputable def sentenceToReal (α : ℝ)
    (atom : ∀ n : ℕ, Affine (Algebra.adjoin ℤ {α}) n → realLanguage.Formula (Fin n))
    (s : AlphaSentence α) : realLanguage.Sentence :=
  (prenexToReal α atom s.formula).relabel Fin.elim0

/-- The true-sentence theories and a faithful presentation in the real scalar language. -/
structure ScalarPresburgerPresentation where
  /-- Membership means truth under integer quantification and real coefficient inclusion. -/
  alphaTheory_spec : ∀ (α : ℝ) (s : AlphaSentence α),
    s ∈ alphaTheory α ↔ s.TrueIn Subtype.val
  /-- Subfield coefficients and constants are interpreted by their inclusion into `ℝ`. -/
  subfieldTheory_spec : ∀ (K : Subfield ℝ) (s : SubfieldSentence K),
    s ∈ subfieldTheory K ↔ s.TrueIn Subtype.val
  /-- Four equal alternating blocks have the indicated integer-tuple semantics. -/
  fourBlocks_spec : ∀ (C : Type) (coe : C → ℝ) (k : ℕ)
      (p : Matrix C (0 + k + k + k + k)),
    (fourBlockSentence C k p).TrueIn coe ↔
      ∃ x₁ : Fin k → ℤ, ∀ x₂ : Fin k → ℤ, ∃ x₃ : Fin k → ℤ, ∀ x₄ : Fin k → ℤ,
        p.Realize coe (Fin.append (Fin.append (Fin.append (Fin.append Fin.elim0 x₁) x₂) x₃) x₄)
  /-- Affine inequalities expressed using only the real scalar language. -/
  affineToReal : ∀ (α : ℝ) (n : ℕ),
    Affine (Algebra.adjoin ℤ {α}) n → realLanguage.Formula (Fin n)
  /-- The affine translation agrees with the real inequality on integer variables. -/
  affineToReal_spec : ∀ (α : ℝ) (n : ℕ) (f : Affine (Algebra.adjoin ℤ {α}) n)
      (x : Fin n → ℤ),
    letI := realStructure α
    (affineToReal α n f).Realize (fun i => (x i : ℝ)) ↔ f.eval Subtype.val x ≤ 0
  /-- The guarded real sentence is true exactly when the original sentence belongs to the theory. -/
  sentenceToReal_spec : ∀ (α : ℝ) (s : AlphaSentence α),
    letI := realStructure α
    (sentenceToReal α (affineToReal α) s).Realize ℝ ↔ s ∈ alphaTheory α

/--
**True theories and real translations of $\alpha$-PA and $K$-PA sentences.** Presburger arithmetic
with scalar multiplications: for every real `α`, an `α`-PA sentence has a finite alternating prefix
of blocks of integer variables and a Boolean matrix of affine inequalities whose coefficients and
constant terms lie in `ℤ[α] = Algebra.adjoin ℤ {α}`. `AlphaSentence` and `SubfieldSentence` reuse
this syntax; the latter replaces the coefficient ring by any `K : Subfield ℝ`.
`fourBlockSentence C k p` specifies the shape `∃ᵏ∀ᵏ∃ᵏ∀ᵏ`. The theories contain precisely the true
sentences, so their decision problems ask whether an input sentence belongs to these sets. For
`α`-PA, the real translation uses addition and iterates of scalar multiplication, with every
quantified block guarded by the integer predicate.

The rational case is ordinary Presburger arithmetic after clearing positive denominators;
its decidability is background to this definition, not a requested decision algorithm here.
Likewise, the algebraic input encoding is background: a primitive irreducible integer polynomial
of degree `d` and a rational isolating interval specify `α`; quadratic means `d = 2`.
The binary integers in `c₀ + c₁α + ⋯ + c₍d₋₁₎α^(d-1)` represent all coefficients directly
when `α` is an algebraic integer. For general algebraic `α`, inequalities acquire this form
after multiplication by a positive integer. These encoding conditions do not restrict the
definition to algebraic scalars.

Source: P. Hieronymi, D. Nguyen and I. Pak, *Presburger Arithmetic with algebraic scalar
multiplications*, Logical Methods in Computer Science 17(3), article 4 (2021), §§1.1 and 7,
definitions (1.1) and (7.1), https://doi.org/10.46298/lmcs-17(3:4)2021;
https://arxiv.org/abs/1805.03624v7.
-/
def_wanted presburgerArithmeticWithScalarMultiplications : ScalarPresburgerPresentation

end MathlibExt.Logic.ScalarPresburgerArithmeticWanted
