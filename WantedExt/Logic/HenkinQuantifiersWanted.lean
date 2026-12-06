/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Henkin quantifiers
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.Logic.Equiv.Finset
public import Mathlib.ModelTheory.Encoding
public import Mathlib.ModelTheory.Semantics

/-!
# Henkin quantifiers

A Henkin (branching) quantifier is a prefix of universal and existential variables ordered only
partially: each existential variable depends on a chosen set of universal ones. This module
defines Henkin quantifiers, the logic `L_σ(𝒬)` of first-order logic with equality over a
vocabulary `σ` extended by a set `𝒬` of Henkin quantifiers, its semantics, its valid sentences,
decidability of such a logic (its set of valid sentences is decidable by a multi-stack machine,
`Cslib.Decidability.TM2Decidable`, under an explicit Gödel numbering), and the special
quantifiers `H n`, `E n` and the families `Hω`, `Eω`. The wanted theorem states the dependency
semantics of `H n` and `E n` and that adding the single quantifier `H 2` to first-order logic
expresses finiteness of the universe, which no first-order sentence expresses.

Variables are de Bruijn levels: a formula with `n` variables in scope speaks about the variables
`0, …, n - 1`. Applying a Henkin quantifier `Q` with `Q.nA` universal and `Q.nE` existential
variables to a formula with `n + (Q.nA + Q.nE)` variables in scope binds the levels
`n, …, n + Q.nA - 1` universally and the next `Q.nE` levels existentially.

## References

* K. Zdanowski, *One Henkin quantifier in the empty vocabulary suffices for undecidability*,
  Fundamenta Informaticae 164(4):375–386, 2019, doi:10.3233/FI-2019-1774; arXiv:1612.07154v1,
  Section 2.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Logic.HenkinQuantifiersWanted

open FirstOrder FirstOrder.Language Cslib.Decidability

universe u v w

/-- **Henkin quantifier.** A Henkin quantifier is a triple $Q = (A, E, D)$ of a finite set
$A$ of universal variables, a finite set $E$ of existential variables, disjoint from $A$, and a
dependency relation $D \subseteq A \times E$; an existential variable $y \in E$ depends on a
universal variable $x \in A$ when $(x, y) \in D$. Here $A = \{0, \dots, n_A - 1\}$ and
$E = \{0, \dots, n_E - 1\}$ are kept apart as the types `Fin nA` and `Fin nE`, so the
universal variable $x_{i+1}$ is `i : Fin nA` and the existential variable $y_{j+1}$ is
`j : Fin nE`. -/
structure HenkinQuantifier where
  /-- The number $n_A$ of universal variables. -/
  nA : ℕ
  /-- The number $n_E$ of existential variables. -/
  nE : ℕ
  /-- The dependency relation $D \subseteq A \times E$. -/
  D : Finset (Fin nA × Fin nE)

namespace HenkinQuantifier

/-- **The quantifier $\mathsf{H}_n$.** The Henkin quantifier with universal variables
$x_1, \dots, x_n$ and existential variables $y_1, \dots, y_n$ in which $y_i$ depends only on
$x_i$. -/
def H (n : ℕ) : HenkinQuantifier where
  nA := n
  nE := n
  D := Finset.univ.filter fun p => p.1 = p.2

/-- **The quantifier $\mathsf{E}_n$.** The Henkin quantifier with universal variables
$x_1, x_2$ and existential variables $y_1, \dots, y_n, z_1, \dots, z_n$ in which each $y_i$
depends only on $x_1$ and each $z_i$ depends only on $x_2$. The existential variables are
`Fin (n + n)`: `j` with `j < n` is $y_{j+1}$ and `j` with `n ≤ j` is $z_{j-n+1}$; the universal
variable `0` is $x_1$ and `1` is $x_2$. -/
def E (n : ℕ) : HenkinQuantifier where
  nA := 2
  nE := n + n
  D := Finset.univ.filter fun p => (p.1 = 0 ↔ (p.2 : ℕ) < n)

end HenkinQuantifier

/-- **The family $\mathsf{H}_\omega$.** The set $\{\mathsf{H}_n : n \ge 2\}$ of Henkin
quantifiers. -/
def Hω : Set HenkinQuantifier := {Q | ∃ n, 2 ≤ n ∧ Q = HenkinQuantifier.H n}

/-- **The family $\mathsf{E}_\omega$.** The set $\{\mathsf{E}_n : n \ge 2\}$ of Henkin
quantifiers. -/
def Eω : Set HenkinQuantifier := {Q | ∃ n, 2 ≤ n ∧ Q = HenkinQuantifier.E n}

/-- **Formulas of $L_\sigma(\mathcal{Q})$.** For a first-order vocabulary $\sigma$ and a set
$\mathcal{Q}$ of Henkin quantifiers, `HFormula σ 𝒬 n` is the type of formulas of first-order
logic with equality over $\sigma$ extended by the quantifiers in $\mathcal{Q}$, with the
variables `0, …, n - 1` in scope: falsity, equations between terms, relation symbols of
$\sigma$ applied to terms, implication, universal quantification, and the application
$Q\,\varphi$ of a quantifier $Q \in \mathcal{Q}$ to a formula $\varphi$ with
$n + (n_A + n_E)$ variables in scope, which binds the variables $n, \dots, n + n_A - 1$ as the
universal variables of $Q$ and the next $n_E$ variables as its existential variables. The other
connectives and the existential quantifier are definable from these. -/
inductive HFormula (σ : Language.{u, v}) (𝒬 : Set HenkinQuantifier) : ℕ → Type (max u v)
  /-- Falsity. -/
  | falsum {n : ℕ} : HFormula σ 𝒬 n
  /-- The equation $t_1 = t_2$. -/
  | equal {n : ℕ} (t₁ t₂ : σ.Term (Fin n)) : HFormula σ 𝒬 n
  /-- A relation symbol applied to terms. -/
  | rel {n l : ℕ} (R : σ.Relations l) (ts : Fin l → σ.Term (Fin n)) : HFormula σ 𝒬 n
  /-- The implication $\varphi \to \psi$. -/
  | imp {n : ℕ} (φ ψ : HFormula σ 𝒬 n) : HFormula σ 𝒬 n
  /-- Universal quantification of the last variable in scope. -/
  | all {n : ℕ} (φ : HFormula σ 𝒬 (n + 1)) : HFormula σ 𝒬 n
  /-- The Henkin quantifier $Q \in \mathcal{Q}$ applied to $\varphi$. -/
  | henkin {n : ℕ} (Q : HenkinQuantifier) (hQ : Q ∈ 𝒬)
      (φ : HFormula σ 𝒬 (n + (Q.nA + Q.nE))) : HFormula σ 𝒬 n

/-- **Sentences of $L_\sigma(\mathcal{Q})$.** Formulas with no variables in scope. -/
abbrev HSentence (σ : Language.{u, v}) (𝒬 : Set HenkinQuantifier) : Type (max u v) :=
  HFormula σ 𝒬 0

namespace HFormula

variable {σ : Language.{u, v}} {𝒬 : Set HenkinQuantifier} {n : ℕ}

/-- **Negation** $\neg\varphi$, defined as $\varphi \to \bot$. -/
def not (φ : HFormula σ 𝒬 n) : HFormula σ 𝒬 n := imp φ falsum

/-- **Conjunction** $\varphi \wedge \psi$, defined as $\neg(\varphi \to \neg\psi)$. -/
def and (φ ψ : HFormula σ 𝒬 n) : HFormula σ 𝒬 n := not (imp φ (not ψ))

/-- **Biconditional** $\varphi \leftrightarrow \psi$, defined as
$(\varphi \to \psi) \wedge (\psi \to \varphi)$. -/
def iff (φ ψ : HFormula σ 𝒬 n) : HFormula σ 𝒬 n := and (imp φ ψ) (imp ψ φ)

/-- **Existential quantification** of the last variable in scope, defined as
$\neg\forall\neg$. -/
def ex (φ : HFormula σ 𝒬 (n + 1)) : HFormula σ 𝒬 n := not (all (not φ))

/-- **Satisfaction in $L_\sigma(\mathcal{Q})$.** For a $\sigma$-structure $M$ and an assignment
$v$ of elements of $M$ to the variables in scope, `φ.Realize v` is the satisfaction relation
$M \models \varphi[v]$ of first-order logic with equality, with the clause for Henkin
quantifiers: for $Q$ with universal variables $x_1, \dots, x_{n_A}$ and existential variables
$y_1, \dots, y_{n_E}$, $M \models Q\,\varphi[v]$ iff there are functions $f_1, \dots, f_{n_E}$,
where $f_j$ is a function on $M$ of the universal variables $\bar{x}_j$ on which $y_j$ depends,
such that $M \models \forall \bar{x}\, \varphi(\bar{x}, f_1(\bar{x}_1), \dots,
f_{n_E}(\bar{x}_{n_E}))[v]$. -/
def Realize {M : Type*} [σ.Structure M] : ∀ {n : ℕ}, HFormula σ 𝒬 n → (Fin n → M) → Prop
  | _, falsum, _ => False
  | _, equal t₁ t₂, v => t₁.realize v = t₂.realize v
  | _, rel R ts, v => Structure.RelMap R fun i => (ts i).realize v
  | _, imp φ ψ, v => Realize φ v → Realize ψ v
  | _, all φ, v => ∀ x : M, Realize φ (Fin.snoc v x)
  | _, henkin Q _ φ, v =>
      ∃ f : (j : Fin Q.nE) → ({i : Fin Q.nA // (i, j) ∈ Q.D} → M) → M,
        ∀ a : Fin Q.nA → M,
          Realize φ (Fin.append v (Fin.append a fun j => f j fun i => a i.1))

end HFormula

/-- **Valid sentences of $L_\sigma(\mathcal{Q})$.** A sentence is valid (a tautology) when it
is true in every nonempty $\sigma$-structure. -/
def Valid {σ : Language.{u, v}} {𝒬 : Set HenkinQuantifier} (φ : HSentence σ 𝒬) : Prop :=
  ∀ (M : Type (max u v)) [Nonempty M] [σ.Structure M], φ.Realize (Fin.elim0 : Fin 0 → M)

/-! ### Gödel numbering and decidability -/

/-- **Gödel number of a Henkin quantifier.** The Cantor pairing of $n_A$, $n_E$ and the code
of the finite set $D$. -/
def HenkinQuantifier.code (Q : HenkinQuantifier) : ℕ :=
  Nat.pair Q.nA (Nat.pair Q.nE (Encodable.encode Q.D))

section Coding

variable {σ : Language.{u, v}} [Encodable (Σ l, σ.Functions l)]
  [Encodable (Σ l, σ.Relations l)] {𝒬 : Set HenkinQuantifier}

/-- **Gödel number of a formula of $L_\sigma(\mathcal{Q})$.** By structural recursion, with a
distinct tag for each constructor and Cantor pairing: terms by Mathlib's encoding of terms,
relation symbols by the given encoding of the relation symbols of all arities, argument tuples by
the code of the list of their terms' codes, and Henkin quantifiers by `HenkinQuantifier.code`. -/
def HFormula.code : ∀ {n : ℕ}, HFormula σ 𝒬 n → ℕ
  | _, .falsum => Nat.pair 0 0
  | _, .equal t₁ t₂ => Nat.pair 1 (Nat.pair (Encodable.encode t₁) (Encodable.encode t₂))
  | _, .rel (l := l) R ts => Nat.pair 2 (Nat.pair
      (Encodable.encode (⟨l, R⟩ : Σ l, σ.Relations l))
      (Encodable.encode (List.ofFn fun i => Encodable.encode (ts i))))
  | _, .imp φ ψ => Nat.pair 3 (Nat.pair φ.code ψ.code)
  | _, .all φ => Nat.pair 4 φ.code
  | _, .henkin Q _ φ => Nat.pair 5 (Nat.pair Q.code φ.code)

variable (σ 𝒬) in
/-- **Decidable logic with Henkin quantifiers.** The logic $L_\sigma(\mathcal{Q})$ is decidable
when its set of valid sentences (tautologies) is decidable: the set of Gödel numbers of valid
sentences is decidable by a multi-stack machine. -/
def IsDecidable : Prop :=
  TM2Decidable fun c : ℕ => ∃ φ : HSentence σ 𝒬, φ.code = c ∧ Valid φ

end Coding

/-! ### The empty vocabulary -/

/-- **Encoding of the function symbols of the empty vocabulary.** The empty vocabulary has no
function symbols; this is the encoding of the empty type of its symbols. -/
instance encodableEmptyFunctions : Encodable (Σ l, Language.empty.Functions l) :=
  Encodable.ofEquiv Empty (Equiv.equivEmpty _)

/-- **Encoding of the relation symbols of the empty vocabulary.** The empty vocabulary has no
relation symbols; this is the encoding of the empty type of its symbols. -/
instance encodableEmptyRelations : Encodable (Σ l, Language.empty.Relations l) :=
  Encodable.ofEquiv Empty (Equiv.equivEmpty _)

/-- **The infinity sentence of $L_\emptyset(\mathsf{H}_2)$.** The sentence
$$
\exists t\; \mathsf{H}_2\, x_1 y_1 x_2 y_2\,
\bigl((x_1 = x_2 \leftrightarrow y_1 = y_2) \wedge \neg\, y_1 = t\bigr)
$$
of the empty vocabulary with the single Henkin quantifier $\mathsf{H}_2$, where $y_1$ depends
only on $x_1$ and $y_2$ only on $x_2$. Inside the quantifier the variables in scope are
`0 = t`, `1 = x₁`, `2 = x₂` (universal), `3 = y₁`, `4 = y₂` (existential). It says that there
is an injective function $f$ on the universe ($f_1 = f_2 = f$) and an element $t$ outside its
range, i.e. that the universe is infinite. -/
def infinitySentence : HSentence Language.empty {HenkinQuantifier.H 2} :=
  HFormula.ex <| HFormula.henkin (n := 1) (HenkinQuantifier.H 2) (Set.mem_singleton _)
    (show HFormula Language.empty {HenkinQuantifier.H 2} 5 from
      HFormula.and
        (HFormula.iff (HFormula.equal (Term.var 1) (Term.var 2))
          (HFormula.equal (Term.var 3) (Term.var 4)))
        (HFormula.not (HFormula.equal (Term.var 3) (Term.var 0))))

/-- **The finiteness sentence of $L_\emptyset(\mathsf{H}_2)$.** The negation
$$
\neg\, \exists t\; \mathsf{H}_2\, x_1 y_1 x_2 y_2\,
\bigl((x_1 = x_2 \leftrightarrow y_1 = y_2) \wedge \neg\, y_1 = t\bigr)
$$
of `infinitySentence`. -/
def finitenessSentence : HSentence Language.empty {HenkinQuantifier.H 2} :=
  HFormula.not infinitySentence

/-- **Henkin quantifiers express finiteness.** A *Henkin quantifier* $Q = (A, E, D)$ has
disjoint finite sets $A$, $E$ of universal and existential variables and a dependency relation
$D \subseteq A \times E$ (`HenkinQuantifier`), and $M \models Q\,\varphi(\bar{x}, \bar{y})$ iff
there are functions $f_1, \dots, f_k$ on $M$ with
$M \models \forall \bar{x}\, \varphi(\bar{x}, f_1(\bar{x}_1), \dots, f_k(\bar{x}_k))$, where
$\bar{x}_i$ lists the universal variables on which $y_i$ depends (`HFormula.Realize`). Then:

1. for the quantifier $\mathsf{H}_n$, in which $y_i$ depends only on $x_i$,
   $M \models \mathsf{H}_n\,\varphi$ iff there are $f_1, \dots, f_n : M \to M$ with
   $M \models \forall \bar{x}\, \varphi(\bar{x}, f_1(x_1), \dots, f_n(x_n))$;
2. for the quantifier $\mathsf{E}_n$, in which each $y_i$ depends only on $x_1$ and each $z_i$
   only on $x_2$, $M \models \mathsf{E}_n\,\varphi$ iff there are
   $g_1, \dots, g_n, h_1, \dots, h_n : M \to M$ with
   $M \models \forall x_1 x_2\, \varphi(x_1, x_2, g_1(x_1), \dots, g_n(x_1), h_1(x_2), \dots,
   h_n(x_2))$;
3. adding the single Henkin quantifier $\mathsf{H}_2$ to first-order logic expresses finiteness
   of the universe: the sentence
   $\neg \exists t\, \mathsf{H}_2 x_1 y_1 x_2 y_2 ((x_1 = x_2 \leftrightarrow y_1 = y_2) \wedge
   y_1 \ne t)$ of $L_\emptyset(\mathsf{H}_2)$ (`finitenessSentence`) holds in a nonempty
   universe $M$ iff $M$ is finite;
4. first-order logic cannot express finiteness: for no vocabulary $\sigma$ is there a
   first-order $\sigma$-sentence true in exactly the finite nonempty $\sigma$-structures.

Source: K. Zdanowski, *One Henkin quantifier in the empty vocabulary suffices for
undecidability*, Fundamenta Informaticae 164(4):375–386, 2019, doi:10.3233/FI-2019-1774;
arXiv:1612.07154v1, Section 2. -/
public theorem_wanted henkinQuantifiersExpressFiniteness :
    (∀ {σ : Language.{u, v}} {𝒬 : Set HenkinQuantifier} (n : ℕ)
        (hQ : HenkinQuantifier.H n ∈ 𝒬) {k : ℕ} (φ : HFormula σ 𝒬 (k + (n + n)))
        {M : Type w} [σ.Structure M] (v : Fin k → M),
        (HFormula.henkin (HenkinQuantifier.H n) hQ φ).Realize v ↔
          ∃ f : Fin n → M → M, ∀ x : Fin n → M,
            φ.Realize (Fin.append v (Fin.append x fun i => f i (x i)))) ∧
      (∀ {σ : Language.{u, v}} {𝒬 : Set HenkinQuantifier} (n : ℕ)
        (hQ : HenkinQuantifier.E n ∈ 𝒬) {k : ℕ} (φ : HFormula σ 𝒬 (k + (2 + (n + n))))
        {M : Type w} [σ.Structure M] (v : Fin k → M),
        (HFormula.henkin (HenkinQuantifier.E n) hQ φ).Realize v ↔
          ∃ g h : Fin n → M → M, ∀ x₁ x₂ : M,
            φ.Realize (Fin.append v
              (Fin.append ![x₁, x₂] (Fin.append (fun i => g i x₁) fun i => h i x₂)))) ∧
      (∀ (M : Type w) [Nonempty M] [Language.empty.Structure M],
        finitenessSentence.Realize (Fin.elim0 : Fin 0 → M) ↔ Finite M) ∧
      ∀ (σ : Language.{u, v}) (ψ : σ.Sentence),
        ¬ ∀ (M : Type (max u v)) [Nonempty M] [σ.Structure M], (M ⊨ ψ ↔ Finite M)

end MathlibExt.Logic.HenkinQuantifiersWanted
