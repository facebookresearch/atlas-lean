/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Hilbert's tenth problem over a ring
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.HilbertTenthOverRingWanted

open Cslib.Decidability

/-- **Coding of a ring by natural numbers.** A coding of a commutative ring $A$ assigns to some
natural numbers $c$ (the codes) an element of $A$, so that every element of $A$ has at least one
code (so $A$ is countable), and equality, addition and multiplication are computable on codes:
there are partial recursive functions which, on codes $c$ and $d$ of $a$ and $b$, halt and return
whether $a = b$, a code of $a + b$ and a code of $a \cdot b$ respectively. Nothing is required of
them on numbers that are not codes. A natural number stands for the finite string over a finite
alphabet with that index in a fixed computable enumeration of all strings, so this is an encoding
of $A$ by finite strings. Codes need not be unique. -/
structure Coding (A : Type*) [CommRing A] where
  /-- The element of `A` coded by `c`, or `none` when `c` is not a code. -/
  val : ℕ → Option A
  /-- Every element of `A` has a code. -/
  surjective : ∀ a : A, ∃ c, val c = some a
  /-- Equality is computable on codes. -/
  computable_eq : ∃ f : ℕ → ℕ →. Bool, Partrec₂ f ∧
    ∀ c d a b, val c = some a → val d = some b → ∃ x ∈ f c d, (x = true ↔ a = b)
  /-- Addition is computable on codes. -/
  computable_add : ∃ f : ℕ → ℕ →. ℕ, Partrec₂ f ∧
    ∀ c d a b, val c = some a → val d = some b → ∃ e ∈ f c d, val e = some (a + b)
  /-- Multiplication is computable on codes. -/
  computable_mul : ∃ f : ℕ → ℕ →. ℕ, Partrec₂ f ∧
    ∀ c d a b, val c = some a → val d = some b → ∃ e ∈ f c d, val e = some (a * b)

/-- **Computable presentation of a ring.** A computable presentation of a countable commutative
ring $R$ is a coding of $R$ by natural numbers (with equality, addition and multiplication
computable on codes) whose set of codes is decidable. -/
structure ComputablePresentation (R : Type*) [CommRing R] extends Coding R where
  /-- The set of codes is decidable. -/
  computablePred_isCode : ComputablePred fun c => ∃ a, val c = some a

namespace Coding

variable {K : Type*} [CommRing K]

/-- **Computable conversion of codings.** A coding $E_1$ of a ring $A$ converts to a coding $E_2$
of $A$ when some partial recursive function sends every $E_1$-code of an element $a$ of $A$ to an
$E_2$-code of the same element $a$. -/
def ConvertsTo (E₁ E₂ : Coding K) : Prop :=
  ∃ g : ℕ →. ℕ, Partrec g ∧ ∀ c a, E₁.val c = some a → ∃ d ∈ g c, E₂.val d = some a

/-- The element of a subring `T` coded by `c` under the restriction of a coding of the ambient
ring: the element coded by `c`, when it lies in `T`. -/
noncomputable def restrictVal (E : Coding K) (T : Subring K) (c : ℕ) : Option T :=
  letI := Classical.propDecidable
  (E.val c).bind fun x => if h : x ∈ T then some ⟨x, h⟩ else none

theorem restrictVal_eq_some {E : Coding K} {T : Subring K} {c : ℕ} {a : T} :
    E.restrictVal T c = some a ↔ E.val c = some (a : K) := by
  unfold restrictVal
  cases h : E.val c with
  | none => simp
  | some x =>
    by_cases hx : x ∈ T
    · simp only [Option.bind_some, hx, ↓reduceDIte, Option.some.injEq]
      exact ⟨fun h' => h' ▸ rfl, fun h' => Subtype.ext h'⟩
    · simp only [Option.bind_some, hx, ↓reduceDIte, reduceCtorEq, false_iff, Option.some.injEq]
      rintro rfl
      exact hx a.2

/-- **Restriction of a coding to a subring.** Given a coding $E$ of a commutative ring $K$ and a
subring $T \subseteq K$, the restricted coding of $T$ has as codes the $E$-codes of the elements
of $T$, each coding the same element. Equality, addition and multiplication are computed on codes
as for $E$, since $T$ is closed under addition and multiplication. Membership of an $E$-code in
the restricted coding need not be decidable. -/
noncomputable def restrict (E : Coding K) (T : Subring K) : Coding T where
  val := E.restrictVal T
  surjective a := by
    obtain ⟨c, hc⟩ := E.surjective a
    exact ⟨c, restrictVal_eq_some.mpr hc⟩
  computable_eq := by
    obtain ⟨f, hf, hfe⟩ := E.computable_eq
    refine ⟨f, hf, fun c d a b ha hb => ?_⟩
    obtain ⟨x, hx, hxe⟩ := hfe c d a b (restrictVal_eq_some.mp ha) (restrictVal_eq_some.mp hb)
    exact ⟨x, hx, hxe.trans Subtype.ext_iff.symm⟩
  computable_add := by
    obtain ⟨f, hf, hfe⟩ := E.computable_add
    refine ⟨f, hf, fun c d a b ha hb => ?_⟩
    obtain ⟨e, he, hee⟩ := hfe c d a b (restrictVal_eq_some.mp ha) (restrictVal_eq_some.mp hb)
    exact ⟨e, he, restrictVal_eq_some.mpr hee⟩
  computable_mul := by
    obtain ⟨f, hf, hfe⟩ := E.computable_mul
    refine ⟨f, hf, fun c d a b ha hb => ?_⟩
    obtain ⟨e, he, hee⟩ := hfe c d a b (restrictVal_eq_some.mp ha) (restrictVal_eq_some.mp hb)
    exact ⟨e, he, restrictVal_eq_some.mpr hee⟩

end Coding

/-- **Inputs of Hilbert's tenth problem.** An input is a pair $(n, L)$ of a number $n$ of unknowns
and a finite list $L$ of terms, each term a pair $(e, c)$ of a list $e$ of exponents and a natural
number $c$ (meant as the code of a coefficient). The term $(e, c)$ stands for the monomial
$a \, x_1^{e_1} \cdots x_n^{e_n}$, where $a$ is the coefficient coded by $c$, and the input stands
for the sum of its terms. -/
abbrev H10Input := ℕ × List (List ℕ × ℕ)

section Problem

variable {R : Type u} [CommRing R] (A : Subring R) (E : Coding A)

/-- **The polynomial of an input.** For a coding $E$ of a subring $A$ and an input $(n, L)$, the
polynomial in $A[x_1, \dots, x_n]$ that is the sum, over the terms $(e, c)$ of $L$, of
$a \, x_1^{e_1} \cdots x_n^{e_n}$, where $a$ is the element of $A$ coded by $c$ (and $0$ when $c$ is
not a code) and $e_i$ is the $i$-th entry of $e$ (and $0$ when $e$ is shorter). -/
noncomputable def H10Input.poly (I : H10Input) : MvPolynomial (Fin I.1) A :=
  (I.2.map fun t => MvPolynomial.C ((E.val t.2).getD 0) *
    ∏ i : Fin I.1, MvPolynomial.X i ^ t.1.getD i 0).sum

/-- **Instances of Hilbert's tenth problem.** For a coding $E$ of a subring $A$, an input $(n, L)$
is an instance when $n \ge 1$, every term of $L$ has exactly $n$ exponents, and the coefficient of
every term is given by an $E$-code. It then stands for a polynomial $f \in A[x_1, \dots, x_n]$
given by the codes of its coefficients, and every such polynomial arises in this way. -/
def H10Input.IsInstance (I : H10Input) : Prop :=
  1 ≤ I.1 ∧ ∀ t ∈ I.2, t.1.length = I.1 ∧ ∃ a, E.val t.2 = some a

/-- **Yes-instances of Hilbert's tenth problem.** For a commutative ring $R$, a subring
$A \subseteq R$ with a coding $E$, and an input $(n, L)$ standing for $f \in A[x_1, \dots, x_n]$,
the input is a yes-instance when $f(r_1, \dots, r_n) = 0$ for some $(r_1, \dots, r_n) \in R^n$. -/
def H10Input.IsYes (I : H10Input) : Prop :=
  ∃ r : Fin I.1 → R, MvPolynomial.eval₂ A.subtype r (H10Input.poly A E I) = 0

/-- **Decidability of Hilbert's tenth problem over a ring.** Let $R$ be a commutative ring with
$1$ and $A \subseteq R$ a countable subring with a coding $E$ (equality, addition and
multiplication computable on codes). Hilbert's tenth problem over $R$ with coefficients in $A$ is
decidable (has a positive answer) when some Turing machine halts on every instance (a number
$n \ge 1$ and a polynomial $f \in A[x_1, \dots, x_n]$ given by the codes of its coefficients) and
accepts exactly the yes-instances, those $f$ with a zero in $R^n$; nothing is required of the
machine on inputs that are not instances.

The machine is the repository's multi-stack machine model, used through `TM2Decidable` on the
step-bounded runs: a multi-stack machine decides the relation $V(I, t, b)$, read as "the run on $I$
has stopped within $t$ steps with answer $b$", every instance $I$ has some $V(I, t, b)$, and every
such $b$ is true exactly when $I$ is a yes-instance. Searching $(t, b)$ in order gives a machine
halting on every instance with the right answer, and conversely the step-bounded runs of such a
machine give such a relation, so the machine need not halt on non-instances.

Source: B. Poonen, *Using elliptic curves of rank one towards the undecidability of Hilbert's
tenth problem over rings of algebraic integers*, ANTS-V, LNCS 2369, Springer, 2002, pp. 33–42,
introduction; K. Eisenträger and A. Shlapentokh, *Hilbert's tenth problem over function fields of
positive characteristic not containing the algebraic closure of a finite field*, J. Eur. Math.
Soc. 19 (2017), 2103–2138, introduction; J. Koenigsmann, *Undecidability in number theory*, in
Model Theory in Algebra, Analysis and Arithmetic, LNM 2111, Springer, 2014, §§3, 5. -/
def HilbertTenthDecidable : Prop :=
  ∃ V : H10Input × ℕ × Bool → Prop, TM2Decidable V ∧
    ∀ I : H10Input, H10Input.IsInstance A E I →
      (∃ t b, V (I, t, b)) ∧ ∀ t b, V (I, t, b) → (b = true ↔ H10Input.IsYes A E I)

end Problem

/-- **Hilbert's tenth problem over a computably presented ring.** For a countable commutative ring
$R$ with a computable presentation $P$, Hilbert's tenth problem over $R$ is decidable when
Hilbert's tenth problem over $R$ with coefficients in $A = R$ (the subring $\top$), coded by $P$,
is decidable. -/
def HilbertTenthDecidableOver {R : Type u} [CommRing R] (P : ComputablePresentation R) : Prop :=
  HilbertTenthDecidable (⊤ : Subring R) (P.toCoding.restrict ⊤)

/-- **Hilbert's tenth problem over a ring of algebraic numbers.** Fix the algebraic closure
$\overline{\mathbb{Q}}$ of $\mathbb{Q}$ and a computable presentation $P$ of it by algebraic-number
codes (for example the minimal polynomial over $\mathbb{Q}$ together with an approximation, in a
fixed embedding $\overline{\mathbb{Q}} \subseteq \mathbb{C}$, singling out one of its roots). For a
subring $S \subseteq \overline{\mathbb{Q}}$, Hilbert's tenth problem over $S$ is decidable when
Hilbert's tenth problem over $S$ with coefficients in $A = S$ is decidable, each coefficient given
by a $P$-code: the inputs are promised to have coefficients in $S$, and membership of a $P$-code
in $S$ need not be decidable. -/
def HilbertTenthDecidableAlgebraic (P : ComputablePresentation (AlgebraicClosure ℚ))
    (S : Subring (AlgebraicClosure ℚ)) : Prop :=
  HilbertTenthDecidable (⊤ : Subring S) ((P.toCoding.restrict S).restrict ⊤)

/-- **Hilbert's tenth problem over a ring does not depend on the coding.** Let $R$ be a
commutative ring with $1$ and $A \subseteq R$ a countable subring. Hilbert's tenth problem over $R$
with coefficients in $A$ is the decision problem asking, for a number $n \ge 1$ and a polynomial
$f \in A[x_1, \dots, x_n]$ given by the codes of its coefficients, whether
$f(r_1, \dots, r_n) = 0$ for some $(r_1, \dots, r_n) \in R^n$; it is decidable when some Turing
machine halts on every instance and accepts exactly the yes-instances, with nothing required on
non-instances (`HilbertTenthDecidable`). Two codings of $A$ that a Turing machine can convert into
each other give the same answer, which is why the sources leave the coding implicit. In
particular, for subrings $S$ of the algebraic closure $\overline{\mathbb{Q}}$ of $\mathbb{Q}$,
coefficients given as algebraic numbers (`HilbertTenthDecidableAlgebraic`), two computable
presentations of $\overline{\mathbb{Q}}$ that a Turing machine converts into each other give the
same answer for every $S$.

Source: B. Poonen, *Using elliptic curves of rank one towards the undecidability of Hilbert's
tenth problem over rings of algebraic integers*, ANTS-V, LNCS 2369, Springer, 2002, pp. 33–42,
introduction (arXiv:math/0204001); K. Eisenträger and A. Shlapentokh, *Hilbert's tenth problem
over function fields of positive characteristic not containing the algebraic closure of a finite
field*, J. Eur. Math. Soc. 19 (2017), 2103–2138, introduction (arXiv:1306.2669); J. Koenigsmann,
*Undecidability in number theory*, in Model Theory in Algebra, Analysis and Arithmetic, LNM 2111,
Springer, 2014, pp. 159–195, §§3, 5 (arXiv:1309.0441). -/
theorem_wanted hilbertTenthDecidable_congr :
    (∀ {R : Type u} [CommRing R] (A : Subring R) (E₁ E₂ : Coding A),
      E₁.ConvertsTo E₂ → E₂.ConvertsTo E₁ →
        (HilbertTenthDecidable A E₁ ↔ HilbertTenthDecidable A E₂)) ∧
    ∀ (P₁ P₂ : ComputablePresentation (AlgebraicClosure ℚ)),
      P₁.toCoding.ConvertsTo P₂.toCoding → P₂.toCoding.ConvertsTo P₁.toCoding →
        ∀ S : Subring (AlgebraicClosure ℚ),
          (HilbertTenthDecidableAlgebraic P₁ S ↔ HilbertTenthDecidableAlgebraic P₂ S)

end Cslib.HilbertTenthOverRingWanted
