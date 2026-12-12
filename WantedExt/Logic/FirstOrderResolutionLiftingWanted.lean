/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logic.SLDResolution

/-!
# The lifting lemma for first-order resolution

First-order clauses as finite multisets of signed atoms, substitution and groundness of clauses,
most general unifiers of two atoms, and the lifting lemma: a ground resolution step and a ground
factoring step on ground instances lift to a first-order resolution step and a first-order
factoring step whose results have the ground results as instances.
-/

@[expose] public section

namespace Cslib.Logic.FirstOrderResolutionLiftingWanted

open Cslib.LogicProgramming

universe u v

variable {L : FirstOrder.Language.{u, v}}

/-- **First-order literal.** A literal is an atom $A$ (a relation symbol applied to first-order
terms over the variables $\mathbb{N}$) together with a sign: the positive literal $A$ or the
negative literal $\neg A$. -/
structure Literal (L : FirstOrder.Language.{u, v}) where
  /-- `true` for the positive literal $A$, `false` for the negative literal $\neg A$. -/
  positive : Bool
  /-- The atom $A$ of the literal. -/
  atom : SLD.Atom L

/-- **Applying a substitution to a literal.** The literal $L\theta$ has the same sign as $L$, and
its atom is obtained from the atom of $L$ by applying $\theta$ to every argument term. -/
def Literal.subst (l : Literal L) (θ : SLD.Substitution L) : Literal L :=
  ⟨l.positive, l.atom.subst θ⟩

/-- **First-order clause.** A clause is a finite multiset of literals, read as their disjunction;
a literal may occur several times. -/
abbrev Clause (L : FirstOrder.Language.{u, v}) := Multiset (Literal L)

/-- **Applying a substitution to a clause.** The clause $C\theta$ is obtained by applying $\theta$
to every literal occurrence of $C$, keeping multiplicities. -/
def Clause.subst (θ : SLD.Substitution L) (C : Clause L) : Clause L :=
  C.map fun l ↦ l.subst θ

/-- **Ground clause.** A clause is ground when no variable occurs in the atom of any of its
literals. -/
def Clause.IsGround (C : Clause L) : Prop :=
  ∀ l ∈ C, l.atom.vars = ∅

/-- **Most general unifier of two atoms.** A first-order substitution $\sigma$ is a most general
unifier of the atoms $A$ and $B$ when the substitution sending each variable $x$ to the encoding
of $\sigma(x)$ is a most general unifier, for terms over function and relation symbols, of the
single equation between the encodings of $A$ and $B$. -/
def IsMGUOfAtoms (σ : SLD.Substitution L) (A B : SLD.Atom L) : Prop :=
  Unification.IsMGU (fun x ↦ SLD.encodeTerm (σ x)) [(SLD.encodeAtom A, SLD.encodeAtom B)]

/-- **Lifting lemma for first-order resolution.** Let $C_1$ and $C_2$ be clauses, read as finite
multisets of literals, such that no variable occurs both in an atom of $C_1$ and in an atom of
$C_2$, and let $\theta_1$, $\theta_2$ be substitutions such that $C_1\theta_1$ and $C_2\theta_2$
are ground.

* Resolution: suppose $C_1\theta_1 = \{K_1\} + D_1$ and $C_2\theta_2 = \{K_2\} + D_2$, where
  $K_2$ is the complement of $K_1$ (the same atom, the opposite sign), so that the ground
  resolution step gives $D_1 + D_2$. Then $C_1 = \{L_1\} + R_1$ and $C_2 = \{L_2\} + R_2$ for
  literals $L_1$, $L_2$ of opposite signs whose atoms have a most general unifier $\sigma$, and
  there is a substitution $\rho$ with $D_1 + D_2 = ((R_1 + R_2)\sigma)\rho$: the ground resolvent
  is an instance of the resolvent $(R_1 + R_2)\sigma$ of $C_1$ and $C_2$.
* Factoring: suppose $C_1\theta_1 = \{K, K\} + E$, so that the ground factoring step gives
  $\{K\} + E$. Then $C_1 = \{L, L'\} + R$ for literals $L$, $L'$ of the same sign whose atoms
  have a most general unifier $\sigma$, and there is a substitution $\rho$ with
  $\{K\} + E = ((\{L\} + R)\sigma)\rho$: the ground factor is an instance of the factor
  $(\{L\} + R)\sigma$ of $C_1$. -/
public theorem_wanted lifting_lemma (C₁ C₂ : Clause L) (θ₁ θ₂ : SLD.Substitution L)
    (hdisj : ∀ l₁ ∈ C₁, ∀ l₂ ∈ C₂, Disjoint l₁.atom.vars l₂.atom.vars)
    (hg₁ : Clause.IsGround (Clause.subst θ₁ C₁)) (hg₂ : Clause.IsGround (Clause.subst θ₂ C₂)) :
    (∀ (k₁ k₂ : Literal L) (D₁ D₂ : Clause L),
      Clause.subst θ₁ C₁ = k₁ ::ₘ D₁ → Clause.subst θ₂ C₂ = k₂ ::ₘ D₂ →
      k₂.positive = !k₁.positive → k₂.atom = k₁.atom →
      ∃ (l₁ l₂ : Literal L) (R₁ R₂ : Clause L) (σ ρ : SLD.Substitution L),
        C₁ = l₁ ::ₘ R₁ ∧ C₂ = l₂ ::ₘ R₂ ∧ l₂.positive = !l₁.positive ∧
        IsMGUOfAtoms σ l₁.atom l₂.atom ∧
        D₁ + D₂ = Clause.subst ρ (Clause.subst σ (R₁ + R₂))) ∧
    (∀ (k : Literal L) (E : Clause L), Clause.subst θ₁ C₁ = k ::ₘ k ::ₘ E →
      ∃ (l l' : Literal L) (R : Clause L) (σ ρ : SLD.Substitution L),
        C₁ = l ::ₘ l' ::ₘ R ∧ l'.positive = l.positive ∧
        IsMGUOfAtoms σ l.atom l'.atom ∧
        k ::ₘ E = Clause.subst ρ (Clause.subst σ (l ::ₘ R)))

end Cslib.Logic.FirstOrderResolutionLiftingWanted
