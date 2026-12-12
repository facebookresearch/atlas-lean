/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.OmegaWord
public import CSLibExt.Logics.LTL.OmegaWord

/-!
# From linear temporal logic to first-order logic of order

Over a finite alphabet, every LTL formula translates into a formula of first-order logic of order
with one free variable, in the first-order structure of an ω-word
(`Cslib.Logic.FOL.omegaWordStructure`): the translation holds of a position exactly when the LTL
formula holds at that position (`Cslib.LTL.Word.SatisfiesAt`).

The translation `Cslib.LTL.Word.toFO` is compositional. An atom holds at a position when the
letter there is one at which the valuation makes the atom true, a finite disjunction of letter
predicates; the Boolean connectives are translated as themselves; `next` is translated with the
successor, defined from the order as the least larger position; and `until` follows its
semantics, with `≤` written as `<` or `=`. The translation of a formula at deeper quantifier
depth is `Cslib.LTL.Word.toFOAt`, which places the current position at a term, so that each
new quantifier binds a fresh de Bruijn variable.

## Main definitions

* `Cslib.LTL.Word.toFO`: the first-order formula, with one free variable, of an LTL formula.

## Main results

* `Cslib.LTL.Word.satisfiesAt_iff_realize_toFO`: an LTL formula holds at a position of an ω-word
  exactly when its translation holds of that position.

## Implementation notes

Rabinovich (§2.3, Theorem 2.1(1)) states the translation for the temporal logic with strict until
and since, over all chains (linear orders with an interpretation of the atoms), and obtains it by
structural induction, with no explicit clauses; there the atoms are the chain's own unary
predicates (§2.1). LTL here has next and non-strict until, over the positions of an ω-word whose
letters carry the atoms through a valuation; the clauses for atoms (through the letters), next and
non-strict until are derived here.

## References

* A. Rabinovich, "A proof of Kamp's theorem", Logical Methods in Computer Science 10(1:14)
  (2014), §§2.1–2.3 and Theorem 2.1(1), numbering of arXiv:1401.2580v3.
-/
@[expose] public section

namespace Cslib.LTL.Word

open FirstOrder FirstOrder.Language Cslib.Logic.FOL

variable {Atom A : Type*} {α : Type*}

-- The strict order `t₁ < t₂` and the order `t₁ ≤ t₂`, written as `t₁ < t₂ ∨ t₁ = t₂`, between two
-- terms of the word language; a term at one more quantifier depth, whose bound variables keep their
-- indices; and the variable bound by the innermost of `n + 1` quantifiers.
local notation:50 t₁ " <ᶠ " t₂:51 => Relations.boundedFormula₂ orderWordLt t₁ t₂
local notation:50 t₁ " ≤ᶠ " t₂:51 =>
  Relations.boundedFormula₂ orderWordLt t₁ t₂ ⊔ Term.bdEqual t₁ t₂
local notation:max "↥ᶠ" t:max => Term.relabel (Sum.map id Fin.castSucc) t
local notation:max "#ᶠ" n:max => Term.var (Sum.inr (Fin.last n))

-- The translation of an LTL formula at a term `t`, at any quantifier depth `n`: each quantifier
-- binds a fresh de Bruijn variable, and the terms of the enclosing depths are lifted.
noncomputable def toFOAt [Finite A] (valuation : A → Atom → Prop) {n : ℕ} :
    Formula Atom → (orderWordLanguage A).Term (α ⊕ Fin n) →
      (orderWordLanguage A).BoundedFormula α n
  | .atom p, t =>
      BoundedFormula.iSup fun a : {a : A // valuation a p} =>
        (orderWordLetter a.1).boundedFormula₁ t
  | .top, _ => ⊤
  | .not φ, t => (toFOAt valuation φ t).not
  | .and φ ψ, t => toFOAt valuation φ t ⊓ toFOAt valuation ψ t
  | .next φ, t =>
      ((↥ᶠ t <ᶠ #ᶠ n) ⊓ ((↥ᶠ ↥ᶠ t <ᶠ #ᶠ (n + 1)) ⊓ (#ᶠ (n + 1) <ᶠ ↥ᶠ #ᶠ n)).ex.not ⊓
        toFOAt valuation φ #ᶠ n).ex
  | .until φ ψ, t =>
      ((↥ᶠ t ≤ᶠ #ᶠ n) ⊓ toFOAt valuation ψ #ᶠ n ⊓
        (((↥ᶠ ↥ᶠ t ≤ᶠ #ᶠ (n + 1)) ⊓ (#ᶠ (n + 1) <ᶠ ↥ᶠ #ᶠ n)).imp
          (toFOAt valuation φ #ᶠ (n + 1))).all).ex

-- A lifted term takes the same value under an assignment extended by one bound variable.
private lemma realize_lift {n : ℕ} [(orderWordLanguage A).Structure ℕ]
    (t : (orderWordLanguage A).Term (α ⊕ Fin n)) (v : α → ℕ) (xs : Fin n → ℕ) (y : ℕ) :
    (↥ᶠ t).realize (Sum.elim v (Fin.snoc xs y)) = t.realize (Sum.elim v xs) := by
  rw [Term.realize_relabel]
  congr 1
  funext i
  cases i <;> simp

-- The innermost bound variable takes the value that extends the assignment.
private lemma realize_last {n : ℕ} [(orderWordLanguage A).Structure ℕ] (v : α → ℕ)
    (xs : Fin n → ℕ) (y : ℕ) :
    (#ᶠ n : (orderWordLanguage A).Term (α ⊕ Fin (n + 1))).realize (Sum.elim v (Fin.snoc xs y)) =
      y := by
  simp

-- Until at a position, in terms of positions.
private lemma satisfiesAt_until {valuation : A → Atom → Prop} {w : ωSequence A} {k : ℕ}
    {φ ψ : Formula Atom} :
    SatisfiesAt valuation w k (.until φ ψ) ↔
      ∃ j, SatisfiesAt valuation w (k + j) ψ ∧ ∀ i < j, SatisfiesAt valuation w (k + i) φ := by
  rw [SatisfiesAt, Satisfies.until_iff]
  simp only [satisfiesAt_drop]

-- The translation at a term holds exactly when the formula holds at the term's value.
private theorem realize_toFOAt [Finite A] (valuation : A → Atom → Prop) (w : ωSequence A)
    (v : α → ℕ) (φ : Formula Atom) :
    ∀ {n : ℕ} (t : (orderWordLanguage A).Term (α ⊕ Fin n)) (xs : Fin n → ℕ),
      @BoundedFormula.Realize _ ℕ (omegaWordStructure w) _ _ (toFOAt valuation φ t) v xs ↔
        SatisfiesAt valuation w (@Term.realize _ ℕ (omegaWordStructure w) _ (Sum.elim v xs) t)
          φ := by
  let := omegaWordStructure w
  induction φ with
  | atom p =>
    intro n t xs
    simp only [toFOAt, BoundedFormula.realize_iSup, BoundedFormula.realize_rel₁,
      relMap_omegaWord_letter, Matrix.cons_val_zero, satisfiesAt_atom]
    exact ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  | top =>
    intro n t xs
    simp [toFOAt, SatisfiesAt, Satisfies]
  | not φ ih =>
    intro n t xs
    simp only [toFOAt, BoundedFormula.realize_not, ih]
    rfl
  | and φ ψ ihφ ihψ =>
    intro n t xs
    simp only [toFOAt, BoundedFormula.realize_inf, ihφ, ihψ]
    rfl
  | next φ ih =>
    intro n t xs
    simp only [toFOAt, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, BoundedFormula.realize_rel₂, relMap_omegaWord_lt,
      Matrix.cons_val_zero, Matrix.cons_val_one, realize_lift, realize_last, ih,
      satisfiesAt_next, not_exists, not_and]
    constructor
    · rintro ⟨y, ⟨hk, hmin⟩, hy⟩
      have : y = t.realize (Sum.elim v xs) + 1 := by
        by_contra hne
        exact hmin (t.realize (Sum.elim v xs) + 1) (by omega) (by omega)
      exact this ▸ hy
    · intro h
      exact ⟨_, ⟨by omega, fun z hz hzy => by omega⟩, h⟩
  | «until» φ ψ ihφ ihψ =>
    intro n t xs
    simp only [toFOAt, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
      BoundedFormula.realize_bdEqual, BoundedFormula.realize_rel₂, relMap_omegaWord_lt,
      Matrix.cons_val_zero, Matrix.cons_val_one, realize_lift, realize_last, ihφ, ihψ,
      satisfiesAt_until]
    set k := t.realize (Sum.elim v xs)
    constructor
    · rintro ⟨y, ⟨hky, hψ⟩, hφ⟩
      refine ⟨y - k, by rwa [Nat.add_sub_cancel' (by omega)], fun i hi => ?_⟩
      exact hφ (k + i) ⟨by omega, by omega⟩
    · rintro ⟨j, hψ, hφ⟩
      refine ⟨k + j, ⟨by omega, hψ⟩, fun z ⟨hkz, hzy⟩ => ?_⟩
      have := hφ (z - k) (by omega)
      rwa [Nat.add_sub_cancel' (by omega)] at this

/-- **First-order translation of LTL.** Let $v$ be a valuation of atoms on the letters of a finite
alphabet $\Sigma$. The first-order translation $\varphi^*(x)$ of an LTL formula $\varphi$, a
formula of first-order logic of order over $\Sigma$ with one free variable $x$, is defined by
recursion on $\varphi$, at any term $t$ in place of $x$: an atom $p$ becomes the disjunction of
$P_a(t)$ over the letters $a$ at which $v$ makes $p$ true; $\top$, $\neg$ and $\wedge$ become
themselves; $(\mathsf{X}\,\varphi)^*(t)$ is
$\exists y\,(t < y \wedge \neg \exists z\,(t < z \wedge z < y) \wedge \varphi^*(y))$; and
$(\varphi \mathbin{\mathsf{U}} \psi)^*(t)$ is
$\exists y\,((t < y \vee t = y) \wedge \psi^*(y) \wedge
\forall z\,(((t < z \vee t = z) \wedge z < y) \to \varphi^*(z)))$, where each quantifier binds
a fresh variable.

Source: A. Rabinovich, "A proof of Kamp's theorem", Logical Methods in Computer Science
10(1:14) (2014), numbering of arXiv:1401.2580v3 (the version read): §2.1 and Theorem 2.1(1); the
clauses for atoms (through the letters), next and non-strict until are derived here. -/
noncomputable def toFO [Finite A] (valuation : A → Atom → Prop) (φ : Formula Atom) :
    (orderWordLanguage A).Formula (Fin 1) :=
  toFOAt valuation φ (Term.var (Sum.inl 0))

/-- **LTL formulas hold where their first-order translations hold.** Let $v$ be a valuation of atoms
on the letters of a finite alphabet $\Sigma$. For every LTL formula $\varphi$, every ω-word $w$
over $\Sigma$ and every position $k$, $\varphi$ holds at position $k$ of $w$ under $v$ if and only
if the first-order translation $\varphi^*(x)$ (`toFO`), a formula of first-order logic of order
with one free variable, holds in the structure of $w$ when $x$ is $k$.

Source: A. Rabinovich, "A proof of Kamp's theorem", Logical Methods in Computer Science
10(1:14) (2014), numbering of arXiv:1401.2580v3 (the version read): §§2.1–2.3, Theorem 2.1(1),
stated there for the temporal logic with strict until and since over all chains; derived here
for atoms read through the letters, next and non-strict until over ω-words. -/
theorem satisfiesAt_iff_realize_toFO [Finite A] (valuation : A → Atom → Prop) (φ : Formula Atom)
    (w : ωSequence A) (k : ℕ) :
    SatisfiesAt valuation w k φ ↔
      @Formula.Realize _ ℕ (omegaWordStructure w) _ (toFO valuation φ) fun _ => k := by
  unfold toFO Formula.Realize
  exact (realize_toFOAt valuation w (fun _ : Fin 1 => k) φ (n := 0) (Term.var (Sum.inl 0)) _).symm

end Cslib.LTL.Word
