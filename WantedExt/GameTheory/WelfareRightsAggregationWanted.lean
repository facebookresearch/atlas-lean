/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Welfare and rights aggregation

Statements of Sen's impossibility of a Paretian liberal, Harsanyi's utilitarian aggregation
theorem and the welfarism (strong neutrality) theorem. Individuals are $1,\dots,n$, preferences
are binary relations on a set $X$ of alternatives, and a utility profile is a map
$u\colon X\to\mathbb{R}^n$.
-/

set_option autoImplicit false

namespace WantedExt.GameTheory.WelfareRightsAggregationWanted

-- Ordering: a complete and transitive relation.
private def IsOrdering {X : Type*} (R : X → X → Prop) : Prop :=
  (∀ x y, R x y ∨ R y x) ∧ ∀ x y z, R x y → R y z → R x z

-- Strict part of a relation: x is related to y but y is not related to x.
private def StrictPart {X : Type*} (R : X → X → Prop) (x y : X) : Prop :=
  R x y ∧ ¬ R y x

-- Social decision function on the unrestricted domain: at every profile of orderings the social
-- relation is reflexive and complete and its strict part has no cycle.
private def IsSocialDecisionFunction {X : Type*} {n : ℕ}
    (f : (Fin n → X → X → Prop) → X → X → Prop) : Prop :=
  ∀ R : Fin n → X → X → Prop, (∀ i, IsOrdering (R i)) →
    (∀ x, f R x x) ∧ (∀ x y, f R x y ∨ f R y x) ∧
      ∀ x, ¬ Relation.TransGen (StrictPart (f R)) x x

-- Weak Pareto principle: unanimous strict preference gives strict social preference.
private def SatisfiesWeakParetoSDF {X : Type*} {n : ℕ}
    (f : (Fin n → X → X → Prop) → X → X → Prop) : Prop :=
  ∀ R : Fin n → X → X → Prop, (∀ i, IsOrdering (R i)) →
    ∀ x y, (∀ i, StrictPart (R i) x y) → StrictPart (f R) x y

-- Individual i is decisive over the pair of distinct alternatives x, y: i's strict preference
-- between them, in either direction, becomes the strict social preference.
private def IsDecisiveOver {X : Type*} {n : ℕ} (f : (Fin n → X → X → Prop) → X → X → Prop)
    (i : Fin n) (x y : X) : Prop :=
  x ≠ y ∧ ∀ R : Fin n → X → X → Prop, (∀ j, IsOrdering (R j)) →
    (StrictPart (R i) x y → StrictPart (f R) x y) ∧
      (StrictPart (R i) y x → StrictPart (f R) y x)

-- Minimal liberalism: two distinct individuals are each decisive over some pair.
private def SatisfiesMinimalLiberalism {X : Type*} {n : ℕ}
    (f : (Fin n → X → X → Prop) → X → X → Prop) : Prop :=
  ∃ j k : Fin n, j ≠ k ∧ ∃ x y z w : X, IsDecisiveOver f j x y ∧ IsDecisiveOver f k z w

/-- **Sen's impossibility of a Paretian liberal.** Let $n$ be a natural number, with individuals
$1,\dots,n$, and let $X$ be a set of alternatives. An ordering of $X$ is a complete and transitive
relation on $X$; the strict part $P$ of a relation $R$ is given by $x\,P\,y$ iff $x\,R\,y$ and not
$y\,R\,x$; and a profile of orderings is a tuple $R=(R_1,\dots,R_n)$ of orderings of $X$, with
strict parts $P_i$.

Sen (1970, Section II, Theorem II; not read; unverified) states that no social decision function on
the unrestricted domain satisfies both the weak Pareto principle and minimal liberalism. The
statement to prove here: there is no rule $f$ assigning a relation $R^f$ on $X$, with strict part
$P^f$, to every tuple $R$ of relations on $X$ such that all three of the following hold:

1. for every profile $R$ of orderings, $R^f$ is reflexive and complete and $P^f$ is acyclic: there
   are no $k\ge 1$ and $x_1,\dots,x_k\in X$ with $x_1\,P^f\,x_2\,P^f\cdots P^f\,x_k\,P^f\,x_1$;
2. (weak Pareto) for every profile $R$ of orderings and all $x,y\in X$, if $x\,P_i\,y$ for every
   individual $i$, then $x\,P^f\,y$;
3. (minimal liberalism) there are individuals $j\ne k$ and alternatives $x\ne y$ and $z\ne w$ such
   that, for every profile $R$ of orderings, $x\,P_j\,y$ implies $x\,P^f\,y$, $y\,P_j\,x$ implies
   $y\,P^f\,x$, $z\,P_k\,w$ implies $z\,P^f\,w$, and $w\,P_k\,z$ implies $w\,P^f\,z$.

Source: Amartya Sen, *The Impossibility of a Paretian Liberal*, Journal of Political Economy
78(1):152–157, 1970, https://doi.org/10.1086/259614, Section II, Theorem II and its proof
(p. 154 onward) (not read; unverified) -/
public theorem_wanted sen_impossibility_paretian_liberal {X : Type*} {n : ℕ} :
    ¬ ∃ f : (Fin n → X → X → Prop) → X → X → Prop,
      IsSocialDecisionFunction f ∧ SatisfiesWeakParetoSDF f ∧ SatisfiesMinimalLiberalism f

/-- **Harsanyi's utilitarian aggregation theorem.** Let $C$ be a finite set of outcomes and $n$ a
natural number, and let $\Delta(C)$ be the set of lotteries on $C$, the functions
$p\colon C\to\mathbb{R}$ with $p(c)\ge 0$ for every $c\in C$ and $\sum_{c\in C}p(c)=1$. Let
$u_0,u_1,\dots,u_n\colon C\to\mathbb{R}$, and for $p\in\Delta(C)$ and $i\in\{0,1,\dots,n\}$ write
$U_i(p)=\sum_{c\in C}p(c)\,u_i(c)$.

Harsanyi (1955, Section III; not read; unverified) states that if society is indifferent between two
prospects whenever every individual is, then social expected utility is, up to an additive constant,
a weighted sum of the individual expected utilities; Weymark (1991, Chapter 8, Theorem 8, parts (b)
and (c); not read; unverified) and d'Aspremont and Mongin (2008, Chapter 7, Section 7.1; not read;
unverified) state versions of this aggregation theorem. The statement to prove here: assume Pareto
indifference, that is, for all $p,q\in\Delta(C)$, if $U_i(p)=U_i(q)$ for every $i\in\{1,\dots,n\}$,
then $U_0(p)=U_0(q)$. Then:

1. there are real numbers $a_1,\dots,a_n$ and $b$ with $U_0(p)=\sum_{i=1}^{n}a_i\,U_i(p)+b$ for
   every $p\in\Delta(C)$;
2. if, for all $p,q\in\Delta(C)$, $U_i(q)\le U_i(p)$ for every $i\in\{1,\dots,n\}$ implies
   $U_0(q)\le U_0(p)$, then such numbers exist with $a_i\ge 0$ for every $i$;
3. if, for all $p,q\in\Delta(C)$, $U_i(q)\le U_i(p)$ for every $i\in\{1,\dots,n\}$ together with
   $U_j(q)<U_j(p)$ for some $j\in\{1,\dots,n\}$ implies $U_0(q)<U_0(p)$, then such numbers exist
   with $a_i>0$ for every $i$.

Sources: John C. Harsanyi, *Cardinal Welfare, Individualistic Ethics, and Interpersonal
Comparisons of Utility*, Journal of Political Economy 63(4):309–321, 1955,
https://doi.org/10.1086/257678, Section III (not read; unverified); John A. Weymark,
*A reconsideration of the Harsanyi–Sen debate on utilitarianism*, in J. Elster and
J. E. Roemer (eds.), Interpersonal Comparisons of Well-Being, Cambridge University Press, 1991,
Chapter 8, Theorem 8, parts (b) and (c) (not read; unverified); Claude d'Aspremont and Philippe
Mongin, *A welfarist version of Harsanyi's aggregation theorem*, in M. Fleurbaey, M. Salles and
J. A. Weymark (eds.), Justice, Political Liberalism, and Utilitarianism: Themes from Harsanyi
and Rawls, Cambridge University Press, 2008, Chapter 7, Section 7.1, pp. 184–185
(not read; unverified) -/
public theorem_wanted harsanyi_utilitarian_aggregation {C : Type*} [Fintype C] {n : ℕ}
    (u₀ : C → ℝ) (u : Fin n → C → ℝ)
    (hIndiff : ∀ p ∈ stdSimplex ℝ C, ∀ q ∈ stdSimplex ℝ C,
      (∀ i, dotProduct p (u i) = dotProduct q (u i)) → dotProduct p u₀ = dotProduct q u₀) :
    (∃ (a : Fin n → ℝ) (b : ℝ), ∀ p ∈ stdSimplex ℝ C,
        dotProduct p u₀ = ∑ i, a i * dotProduct p (u i) + b) ∧
    ((∀ p ∈ stdSimplex ℝ C, ∀ q ∈ stdSimplex ℝ C,
        (∀ i, dotProduct q (u i) ≤ dotProduct p (u i)) → dotProduct q u₀ ≤ dotProduct p u₀) →
      ∃ (a : Fin n → ℝ) (b : ℝ), (∀ i, 0 ≤ a i) ∧ ∀ p ∈ stdSimplex ℝ C,
        dotProduct p u₀ = ∑ i, a i * dotProduct p (u i) + b) ∧
    ((∀ p ∈ stdSimplex ℝ C, ∀ q ∈ stdSimplex ℝ C,
        (∀ i, dotProduct q (u i) ≤ dotProduct p (u i)) →
          (∃ j, dotProduct q (u j) < dotProduct p (u j)) → dotProduct q u₀ < dotProduct p u₀) →
      ∃ (a : Fin n → ℝ) (b : ℝ), (∀ i, 0 < a i) ∧ ∀ p ∈ stdSimplex ℝ C,
        dotProduct p u₀ = ∑ i, a i * dotProduct p (u i) + b)

-- Social welfare functional on the unrestricted domain: every utility profile gets an ordering.
private def IsSocialWelfareFunctional {X : Type*} {n : ℕ}
    (F : (X → Fin n → ℝ) → X → X → Prop) : Prop :=
  ∀ u, IsOrdering (F u)

-- Independence of irrelevant alternatives: the social ranking of x and y depends only on the
-- utility vectors of x and y.
private def SatisfiesIIA {X : Type*} {n : ℕ} (F : (X → Fin n → ℝ) → X → X → Prop) : Prop :=
  ∀ (u u' : X → Fin n → ℝ) (x y : X), u x = u' x → u y = u' y → (F u x y ↔ F u' x y)

-- Pareto indifference: alternatives with equal utility vectors are socially indifferent.
private def SatisfiesParetoIndifference {X : Type*} {n : ℕ}
    (F : (X → Fin n → ℝ) → X → X → Prop) : Prop :=
  ∀ (u : X → Fin n → ℝ) (x y : X), u x = u y → F u x y ∧ F u y x

/-- **Welfarism theorem (strong neutrality).** Let $n$ be a natural number and let $X$ be a set with
at least three elements. A utility profile is a map $u\colon X\to\mathbb{R}^n$, written
$u(x)=(u_1(x),\dots,u_n(x))$. Let $F$ assign to every utility profile $u$ a relation $R_u$ on $X$
that is complete and transitive.

d'Aspremont and Gevers (1977, Lemmas 2 and 3; not read; unverified) state that, with at least three
alternatives, a social welfare functional on the unrestricted domain that satisfies independence of
irrelevant alternatives and Pareto indifference ranks the alternatives through a single ordering of
their utility vectors. The statement to prove here: assume independence of irrelevant alternatives
(for all profiles $u,u'$ and all $x,y\in X$ with $u(x)=u'(x)$ and $u(y)=u'(y)$, $x\,R_u\,y$ iff
$x\,R_{u'}\,y$) and Pareto indifference (for every profile $u$ and all $x,y\in X$ with $u(x)=u(y)$,
both $x\,R_u\,y$ and $y\,R_u\,x$). Then there is a complete and transitive relation $R^{\ast}$ on
$\mathbb{R}^n$ such that $x\,R_u\,y$ iff $u(x)\,R^{\ast}\,u(y)$, for every profile $u$ and all
$x,y\in X$.

Source: Claude d'Aspremont and Louis Gevers, *Equity and the Informational Basis of Collective
Choice*, The Review of Economic Studies 44(2):199–209, 1977, https://doi.org/10.2307/2297061,
Lemmas 2 and 3 (not read; unverified) -/
public theorem_wanted welfarism_strong_neutrality {X : Type*} {n : ℕ}
    (hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (F : (X → Fin n → ℝ) → X → X → Prop) (hF : IsSocialWelfareFunctional F)
    (hIIA : SatisfiesIIA F) (hPI : SatisfiesParetoIndifference F) :
    ∃ Rstar : (Fin n → ℝ) → (Fin n → ℝ) → Prop, IsOrdering Rstar ∧
      ∀ (u : X → Fin n → ℝ) (x y : X), F u x y ↔ Rstar (u x) (u y)

end WantedExt.GameTheory.WelfareRightsAggregationWanted
