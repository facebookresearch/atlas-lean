# The Multiple Reachability Problem

Given a rational square matrix and two sets of real row vectors, can one orbit starting in the first set visit at least $m$ **distinct points** of the second?

An instance consists of positive integers $d$ and $m$, a matrix $M \in \mathbb{Q}^{d \times d}$ and descriptions of two semialgebraic sets $S,T \subseteq \mathbb{R}^d$. The source is $S$ and the target is $T$. The answer is yes precisely when

$$
\exists p \in S,\qquad \bigl|\{pM^n : n = 0,1,2,\ldots\} \cap T\bigr| \ge m .
$$

Time zero counts. Returning to a point already visited does not increase the count. The same $p$ must witness all $m$ visits. Neither $p$ nor the visit times are part of the input. For $m=1$ this is ordinary reachability.

**Input convention.** Each set is given by a finite Boolean combination of polynomial inequalities with rational coefficients, not by arbitrary real parameters. Use a list of polynomials in $d$ variables and a formula built from true, false, conjunction, disjunction, negation and tests $P_i(x) \le 0$ indexed by valid entries of that list. A polynomial is a list of monomials, each with a rational coefficient and $d$ nonnegative integer exponents; the empty sum is zero. Matrix entries and coefficients are given as integer numerators with positive denominators. The list and formula conventions are those of the linked constraint systems.

## Depends on

- [Semialgebraic set](../../../../../Logic/model-theory/wilkie-s-conjecture/is-semialgebraic.md)
- [Semialgebraic constraint systems](../../../../../TheoryOfComputation/completeness-other-classes/semialgebraic-motion-planning/instance.md)
- [Boolean formulas on polynomial constraints](../../../../../TheoryOfComputation/completeness-other-classes/semialgebraic-motion-planning/formula.md)
- [Valid indices in a formula](../../../../../TheoryOfComputation/completeness-other-classes/semialgebraic-motion-planning/well-formed.md)
- [Set denoted by a constraint system](../../../../../TheoryOfComputation/completeness-other-classes/semialgebraic-motion-planning/denote.md)

## Proof depends on

None.

## Sources

- T. Karimov, E. Kelmendi, J. Ouaknine and J. Worrell, [*Multiple reachability in linear dynamical systems*][karimov2025multiple], LICS 2025, IEEE, pp. 651–663, arXiv:2403.06515v2, Section I, definition of the problem (not read; unverified).
- For the representation of the sets: `MetaMathlibExt.SemialgebraicInstance` in `library/MathlibExt/Computability/SemialgebraicInstance.lean`, from `Monomial` through `Instance.denote`.

[karimov2025multiple]: https://arxiv.org/abs/2403.06515v2
