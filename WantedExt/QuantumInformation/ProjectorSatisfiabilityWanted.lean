/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.BooleanAlgebra.Defs
public import WantedExt.Analysis.GleasonWanted

/-!
# Satisfiability in partial Boolean algebras of projectors — wishlist

This file defines Kochen–Specker partial Boolean algebras, their morphisms and quotients,
closure of a class under collapse, meaningful substitution of propositional formulas, weak and
strong satisfiability in classes of partial Boolean algebras, and the projector partial Boolean
algebras of real and complex Hilbert spaces. It records as a `theorem_wanted` that every member
of the projector classes `𝐏(𝕂^{<ω})` and `𝐏(𝕂^∞)` is a partial Boolean algebra, and that weak and
strong satisfiability coincide on every class of partial Boolean algebras that is closed under
collapse and omits the trivial algebra.
-/

@[expose] public section

namespace MathlibExt.QuantumInformation.ProjectorSatisfiabilityWanted

open MathlibExt.Analysis.GleasonWanted.Analysis (IsOrthProj)

universe u

/-- **Partial Boolean structure.** The data of a partial Boolean algebra on a set $A$:
distinguished elements $0_A, 1_A \in A$, a binary relation $\odot_A$ on $A$ (commeasurability),
a function $\neg_A : A \to A$, and functions $\vee_A, \wedge_A : \odot_A \to A$, defined only on
commeasurable pairs. The axioms are `PartialBooleanStructure.IsPartialBooleanAlgebra`. -/
structure PartialBooleanStructure (A : Type u) where
  /-- The bottom element $0_A$. -/
  zero : A
  /-- The top element $1_A$. -/
  one : A
  /-- The commeasurability relation $\odot_A$. -/
  commeas : A → A → Prop
  /-- The negation $\neg_A$. -/
  neg : A → A
  /-- The join $a \vee_A b$, defined when $a \odot_A b$. -/
  join : (a b : A) → commeas a b → A
  /-- The meet $a \wedge_A b$, defined when $a \odot_A b$. -/
  meet : (a b : A) → commeas a b → A

namespace PartialBooleanStructure

variable {A : Type u} (P : PartialBooleanStructure A)

/-- **The operations form a Boolean algebra on a subset.** For a partial Boolean structure $P$ on
$A$ and a subset $T \subseteq A$, the tuple $(T, 0_A, 1_A, \neg_A|_T, \vee_A|_T, \wedge_A|_T)$ is a
Boolean algebra: there is a Boolean algebra structure on $T$ whose bottom, top, complement, join
and meet are $0_A$, $1_A$, $\neg_A$, $\vee_A$ and $\wedge_A$ (in particular $T$ is closed under
these operations). -/
def FormsBooleanAlgebraOn (T : Set A) : Prop :=
  ∃ B : BooleanAlgebra T, letI := B;
    ((⊥ : T) : A) = P.zero ∧ ((⊤ : T) : A) = P.one ∧
    (∀ a : T, ((aᶜ : T) : A) = P.neg a) ∧
    (∀ (a b : T) (h : P.commeas a b), ((a ⊔ b : T) : A) = P.join a b h) ∧
    (∀ (a b : T) (h : P.commeas a b), ((a ⊓ b : T) : A) = P.meet a b h)

/-- **Partial Boolean algebra** (Kochen–Specker). A partial Boolean structure $P$ on $A$ is a
partial Boolean algebra if its commeasurability relation $\odot_A$ is reflexive and symmetric and
it satisfies the extension condition: every set $S \subseteq A$ of pairwise commeasurable
elements is contained in a set $T \supseteq S \cup \{0_A, 1_A\}$ of pairwise commeasurable
elements on which the operations of $P$ form a Boolean algebra. -/
def IsPartialBooleanAlgebra : Prop :=
  (∀ a : A, P.commeas a a) ∧
  (∀ a b : A, P.commeas a b → P.commeas b a) ∧
  ∀ S : Set A, S.Pairwise P.commeas →
    ∃ T : Set A, S ⊆ T ∧ P.zero ∈ T ∧ P.one ∈ T ∧ T.Pairwise P.commeas ∧
      P.FormsBooleanAlgebraOn T

/-- **Morphism of partial Boolean algebras.** A function $f : A \to B$ between partial Boolean
structures $P$ on $A$ and $Q$ on $B$ is a morphism if it preserves commeasurability, the
distinguished elements $0$ and $1$, negation, and the join and meet of every commeasurable pair. -/
structure IsHom {B : Type u} (Q : PartialBooleanStructure B) (f : A → B) : Prop where
  /-- $f$ preserves commeasurability. -/
  map_commeas : ∀ {a b : A}, P.commeas a b → Q.commeas (f a) (f b)
  /-- $f(0_A) = 0_B$. -/
  map_zero : f P.zero = Q.zero
  /-- $f(1_A) = 1_B$. -/
  map_one : f P.one = Q.one
  /-- $f(\neg_A a) = \neg_B f(a)$. -/
  map_neg : ∀ a : A, f (P.neg a) = Q.neg (f a)
  /-- $f(a \vee_A b) = f(a) \vee_B f(b)$ for commeasurable $a, b$. -/
  map_join : ∀ (a b : A) (h : P.commeas a b), f (P.join a b h) = Q.join (f a) (f b) (map_commeas h)
  /-- $f(a \wedge_A b) = f(a) \wedge_B f(b)$ for commeasurable $a, b$. -/
  map_meet : ∀ (a b : A) (h : P.commeas a b), f (P.meet a b h) = Q.meet (f a) (f b) (map_commeas h)

/-- **Quotient of a partial Boolean algebra by a relation.** For a partial Boolean structure $P$
on $A$ and a binary relation $\circledcirc$ on $A$, a partial Boolean structure $Q$ on $B$ with a
map $\upsilon : A \to B$ is a $\circledcirc$-quotient $A \backslash \circledcirc$ of $A$ if $Q$ is a
partial Boolean algebra and
* (Q1) $\upsilon$ is a morphism with $\upsilon(a) = \upsilon(b)$ whenever $a \circledcirc b$, and
* (Q2) for every morphism $h : A \to C$ into a partial Boolean algebra $R$ on $C$ with
  $h(a) = h(b)$ whenever $a \circledcirc b$, there is a unique morphism $\bar h : B \to C$ with
  $\bar h \circ \upsilon = h$.

Test algebras $C$ in (Q2) range over the universe of $A$ and $B$. -/
def IsQuotient (r : A → A → Prop) {B : Type u} (Q : PartialBooleanStructure B) (υ : A → B) :
    Prop :=
  Q.IsPartialBooleanAlgebra ∧ P.IsHom Q υ ∧ (∀ a b : A, r a b → υ a = υ b) ∧
  ∀ (C : Type u) (R : PartialBooleanStructure C), R.IsPartialBooleanAlgebra →
    ∀ h : A → C, P.IsHom R h → (∀ a b : A, r a b → h a = h b) →
      ∃! g : B → C, Q.IsHom R g ∧ g ∘ υ = h

end PartialBooleanStructure

/-- **Closure under collapse.** A class $\mathcal{C}$ of partial Boolean structures (each bundled
with its carrier) is closed under collapse if for every $A \in \mathcal{C}$ and every
$a \in A$ with $a \ne 0_A$, the $\circledcirc$-quotient $A \backslash \circledcirc$ for
$\circledcirc = \{(a, 1_A)\}$ lies in $\mathcal{C}$.

The quotient is determined only up to isomorphism, and the source takes every class to be closed
under isomorphism; accordingly, membership is asserted for some $\circledcirc$-quotient. -/
def ClosedUnderCollapse (C : Set (Σ A : Type u, PartialBooleanStructure A)) : Prop :=
  ∀ X ∈ C, ∀ a : X.1, a ≠ X.2.zero →
    ∃ Y ∈ C, ∃ υ : X.1 → Y.1,
      X.2.IsQuotient (fun b c => b = a ∧ c = X.2.one) Y.2 υ

/-- **Propositional formulas** over the variables $p_0, p_1, p_2, \dots$, built from the
variables and $\top$ with the connectives $\neg$, $\vee$ and $\wedge$. -/
inductive PBAFormula : Type
  /-- The variable $p_i$. -/
  | var (i : ℕ) : PBAFormula
  /-- The constant $\top$. -/
  | top : PBAFormula
  /-- The negation $\neg \varphi$. -/
  | neg (φ : PBAFormula) : PBAFormula
  /-- The disjunction $\varphi \vee \psi$. -/
  | or (φ ψ : PBAFormula) : PBAFormula
  /-- The conjunction $\varphi \wedge \psi$. -/
  | and (φ ψ : PBAFormula) : PBAFormula

namespace PartialBooleanStructure

variable {A : Type u} (P : PartialBooleanStructure A)

open Classical in
/-- **Meaningful substitution.** For a partial Boolean structure $P$ on $A$, an assignment
$\alpha$ of elements of $A$ to the variables and a propositional formula $\varphi$,
`P.eval α φ` is `some` $\varphi^A(\alpha)$ when $\alpha$ lies in the meaningful domain
$D_\varphi$ and `none` otherwise. By recursion on $\varphi$: $\top$ and $p_i$ are defined
everywhere, with values $1_A$ and $\alpha(p_i)$; $\neg\psi$ has the domain of $\psi$ and value
$\neg_A \psi^A(\alpha)$; and $\psi_1 \bowtie \psi_2$, for $\bowtie \in \{\vee, \wedge\}$, is
defined at $\alpha$ exactly when both $\psi_1$ and $\psi_2$ are and
$\psi_1^A(\alpha) \odot_A \psi_2^A(\alpha)$, with value
$\psi_1^A(\alpha) \bowtie_A \psi_2^A(\alpha)$. -/
noncomputable def eval (α : ℕ → A) : PBAFormula → Option A
  | .var i => some (α i)
  | .top => some P.one
  | .neg φ => (eval α φ).map P.neg
  | .or φ ψ => (eval α φ).bind fun a => (eval α ψ).bind fun b =>
      if h : P.commeas a b then some (P.join a b h) else none
  | .and φ ψ => (eval α φ).bind fun a => (eval α ψ).bind fun b =>
      if h : P.commeas a b then some (P.meet a b h) else none

/-- **Weak satisfaction.** A propositional formula $\varphi$ is weakly satisfied in $P$ if
$\varphi^A(\alpha) \ne 0_A$ for some assignment $\alpha$ in the meaningful domain $D_\varphi$. -/
def WeaklySatisfies (φ : PBAFormula) : Prop :=
  ∃ (α : ℕ → A) (a : A), P.eval α φ = some a ∧ a ≠ P.zero

/-- **Strong satisfaction.** A propositional formula $\varphi$ is strongly satisfied in $P$ if
$\varphi^A(\alpha) = 1_A$ for some assignment $\alpha$ in the meaningful domain $D_\varphi$. -/
def StronglySatisfies (φ : PBAFormula) : Prop :=
  ∃ α : ℕ → A, P.eval α φ = some P.one

end PartialBooleanStructure

/-- **Weak satisfiability problem** $\mathbf{SAT}^{\ne 0}(\mathcal{C})$. For a class
$\mathcal{C}$ of partial Boolean structures (each bundled with its carrier), the set of
propositional formulas that are weakly satisfied in some member of $\mathcal{C}$. -/
def satWeak (C : Set (Σ A : Type u, PartialBooleanStructure A)) : Set PBAFormula :=
  {φ | ∃ X ∈ C, X.2.WeaklySatisfies φ}

/-- **Strong satisfiability problem** $\mathbf{SAT}^{= 1}(\mathcal{C})$. For a class
$\mathcal{C}$ of partial Boolean structures (each bundled with its carrier), the set of
propositional formulas that are strongly satisfied in some member of $\mathcal{C}$. -/
def satStrong (C : Set (Σ A : Type u, PartialBooleanStructure A)) : Set PBAFormula :=
  {φ | ∃ X ∈ C, X.2.StronglySatisfies φ}

section Projectors

variable (𝕜 : Type) [RCLike 𝕜] (H : Type u) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- **Projectors** $\mathbf{P}(\mathcal{H})$. For a real or complex Hilbert space $\mathcal{H}$
(scalars $\mathbb{K}$), the set of orthogonal projections on $\mathcal{H}$: the bounded operators
$E$ with $E^2 = E = E^*$. For complex $\mathcal{H}$ these are the operators satisfying `IsOrthProj`
(`isStarProjection_iff_isOrthProj`). -/
abbrev Projector : Type u :=
  {E : H →L[𝕜] H // IsStarProjection E}

/-- **Projector partial Boolean structure** on $\mathbf{P}(\mathcal{H})$: $1 = I$, $0 = 0$,
$E \odot F$ iff $EF = FE$, $\neg E = I - E$, $E \vee F = E + F - EF$ and $E \wedge F = EF$. -/
def projectorStructure : PartialBooleanStructure (Projector 𝕜 H) where
  zero := ⟨0, IsStarProjection.zero _⟩
  one := ⟨1, IsStarProjection.one _⟩
  commeas E F := (E : H →L[𝕜] H) * F = F * E
  neg E := ⟨1 - E, E.2.one_sub⟩
  join E F h := ⟨E + F - E * F, IsStarProjection.add_sub_mul_of_commute h E.2 F.2⟩
  meet E F h := ⟨E * F, E.2.mul F.2 h⟩

end Projectors

/-- For a complex Hilbert space, the projectors of `Projector` are exactly the orthogonal
projections `IsOrthProj`. -/
theorem isStarProjection_iff_isOrthProj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (E : H →L[ℂ] H) :
    IsStarProjection E ↔ IsOrthProj E :=
  isStarProjection_iff E

/-- **The class** $\mathbf{P}(\mathbb{K}^{<\omega}) = \{\mathbf{P}(\mathbb{K}^d) : d \ge 1\}$ of
projector partial Boolean structures of the nonzero finite-dimensional $\mathbb{K}$-Hilbert
spaces $\mathbb{K}^d$. -/
def projectorClassFinDim (𝕜 : Type) [RCLike 𝕜] :
    Set (Σ A : Type, PartialBooleanStructure A) :=
  {X | ∃ d : ℕ, 1 ≤ d ∧ X = ⟨_, projectorStructure 𝕜 (EuclideanSpace 𝕜 (Fin d))⟩}

/-- **The class** $\mathbf{P}(\mathbb{K}^\infty)$ of projector partial Boolean structures of all
nonzero $\mathbb{K}$-Hilbert spaces (with carrier in the universe `u`). -/
def projectorClass (𝕜 : Type) [RCLike 𝕜] :
    Set (Σ A : Type u, PartialBooleanStructure A) :=
  {X | ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
    (_ : CompleteSpace H), Nontrivial H ∧ X = ⟨_, projectorStructure 𝕜 H⟩}

/-- **Satisfiability in partial Boolean algebras of projectors.**

1. *Projector algebras are partial Boolean algebras.* Let $\mathbb{K} \in \{\mathbb{R},
   \mathbb{C}\}$. For every nonzero $\mathbb{K}$-Hilbert space $\mathcal{H}$, finite-dimensional
   ($\mathcal{H} = \mathbb{K}^d$, $d \ge 1$) or not, the orthogonal projections on $\mathcal{H}$
   with $0$, $I$, commutation as commeasurability, $\neg E = I - E$, $E \vee F = E + F - EF$ and
   $E \wedge F = EF$ form a partial Boolean algebra. So $\mathbf{P}(\mathbb{K}^{<\omega})$ and
   $\mathbf{P}(\mathbb{K}^\infty)$ are classes of partial Boolean algebras, and
   `satWeak (projectorClassFinDim 𝕜)`, `satStrong (projectorClassFinDim 𝕜)`,
   `satWeak (projectorClass 𝕜)` and `satStrong (projectorClass 𝕜)` are the satisfiability
   problems $\mathbf{SAT}^{\ne 0}(\mathbf{P}(\mathbb{K}^{<\omega}))$,
   $\mathbf{SAT}^{=1}(\mathbf{P}(\mathbb{K}^{<\omega}))$,
   $\mathbf{SAT}^{\ne 0}(\mathbf{P}(\mathbb{K}^\infty))$ and
   $\mathbf{SAT}^{=1}(\mathbf{P}(\mathbb{K}^\infty))$, whose input is a propositional formula.
2. *Weak and strong satisfiability coincide under collapse* (Proposition 3.3 of the source). If
   $\mathcal{C}$ is a class of partial Boolean algebras that is closed under collapse and does not
   contain the trivial algebra $\mathbf{1}$ (no member has $0 = 1$), then
   $\mathbf{SAT}^{\ne 0}(\mathcal{C}) = \mathbf{SAT}^{=1}(\mathcal{C})$; this common set is
   written $\mathbf{SAT}(\mathcal{C})$.

The scalars range over `RCLike` fields, that is $\mathbb{R}$ and $\mathbb{C}$. An assignment gives
a value to every variable $p_i$; since a partial Boolean algebra is nonempty, this is equivalent to
assigning the finitely many variables of a formula. A partial Boolean algebra with $0 = 1$ has a
single element, so "$\mathbf{1} \notin \mathcal{C}$" is stated as $0 \ne 1$ in every member. The
statement does not assert that the projector classes are closed under collapse.

Source: A. Dawar and N. Shah, Complexity of satisfiability in Kochen–Specker partial Boolean
algebras, 41st Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2026), LIPIcs 380,
37:1–37:25, 2026, doi:10.4230/LIPIcs.LICS.2026.37; arXiv:2602.24164v1, Definitions 2.1, 2.3 and
2.4, Section 3 (Definition 3.2 and Proposition 3.3), Definition 5.1 and Section 7. -/
public theorem_wanted projector_satisfiability :
    (∀ (𝕜 : Type) [RCLike 𝕜],
      (∀ X ∈ projectorClassFinDim 𝕜, X.2.IsPartialBooleanAlgebra) ∧
      (∀ X ∈ projectorClass.{u} 𝕜, X.2.IsPartialBooleanAlgebra)) ∧
    ∀ C : Set (Σ A : Type u, PartialBooleanStructure A),
      (∀ X ∈ C, X.2.IsPartialBooleanAlgebra) →
      ClosedUnderCollapse C →
      (∀ X ∈ C, X.2.zero ≠ X.2.one) →
      satWeak C = satStrong C

end MathlibExt.QuantumInformation.ProjectorSatisfiabilityWanted
