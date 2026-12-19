# Studeny: discrete conditional independence models admit no finite complete axiomatization

Probabilistic conditional independence cannot be captured by finitely many inference rules: for every bound on the number of antecedents there are valid implications among conditional independence statements that need more.

**Theorem (no finite complete axiomatization).** For a finite set $N$, call a set $\mathcal I$ of triples $(A,B\mid C)$ of pairwise disjoint subsets of $N$ *probabilistically representable* if there is a law $P$ of discrete random variables $(X_i)_{i\in N}$ such that $(A,B\mid C)\in\mathcal I$ exactly when $X_A\perp\!\!\!\perp X_B\mid X_C$ under $P$. There is no finite system of inference rules, each of the form "if $t_1,\dots,t_k\in\mathcal I$ then $t\in\mathcal I$" with $k$ bounded and the triples expressed by set-theoretic terms in the variables of the rule, such that for every finite $N$ a set of triples is closed under the rules if and only if it is probabilistically representable. The same holds for conditional independence among jointly Gaussian random vectors.

## Expansion

Studeny's argument exhibits, for each $k$, a valid implication over a ground set of size growing with $k$ whose antecedent set cannot be reduced, so any finite rule set misses an implication. Sullivant's Gaussian version uses binomial ideals of the Gaussian conditional independence variety. A good expansion first defines conditional independence models and their closure under inference rules, states the semigraphoid axioms as a non-complete rule system, and records the explicit cyclic family of implications that witnesses the failure.

## Depends on

- [Decomposition](../../../../Probability/random-fields/conditional-independence-on-finite-configuration/semigraphoid-lemmas-for-finite-conditional-indep/cond-indep-decomp.md)
- [Weak union](../../../../Probability/random-fields/conditional-independence-on-finite-configuration/semigraphoid-lemmas-for-finite-conditional-indep/cond-indep-weak-union.md)
- [Conditional independence implication is undecidable](../../../../InformationTheory/information-inequalities/undecidability-of-information-inequalities/conditional-independence-implication-is-undecidable.md)

## Proof depends on

- [Decomposition](../../../../Probability/random-fields/conditional-independence-on-finite-configuration/semigraphoid-lemmas-for-finite-conditional-indep/cond-indep-decomp.md)
- [Weak union](../../../../Probability/random-fields/conditional-independence-on-finite-configuration/semigraphoid-lemmas-for-finite-conditional-indep/cond-indep-weak-union.md)

## Sources

- M. Studeny, *Probabilistic Conditional Independence Structures*, Information Science and Statistics, Springer, 2005. Chapter 4, discussion of the non-existence of a finite axiomatic characterization (result of Studeny 1992). <https://doi.org/10.1007/b138557>
- S. Sullivant, *Gaussian conditional independence relations have no finite complete characterization*, Journal of Pure and Applied Algebra 213(8):1502-1506, 2009. Theorem 1. <https://doi.org/10.1016/j.jpaa.2008.11.026>
