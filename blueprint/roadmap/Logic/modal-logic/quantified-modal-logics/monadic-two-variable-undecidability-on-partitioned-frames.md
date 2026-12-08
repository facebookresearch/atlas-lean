# Monadic two-variable undecidability on partitioned frames

Let $L$ be a propositional modal logic. Suppose it has a validating Kripke frame $(W,R)$ with a point $w_0$ and an infinite partition $(W_i)_{i\in I}$ of $W$ into nonempty classes. Assume that for **every** $i\in I$ and every $w$ such that $w=w_0$ or $w_0Rw$, there exists $v\in W_i$ with $wRv$. Then membership in the monadic two-variable fragment of $\mathbf Q^eL$ is undecidable.

An input is a finite formula built from unary predicate symbols applied to $x$ or $y$, using $\wedge,\neg,\Box,\forall$. The quantifiers may rebind either variable; there are no constants, function symbols or equality. The number of unary predicate symbols in an input is not bounded by one. For the fixed $L$, the decision question is validity: does the formula hold in **every** expanding-domain predicate model on **every** frame validating $L$, at every world and under every local-domain assignment? Predicate interpretations may vary by world. An individual quantifier ranges over the current domain; modal evaluation keeps the assignment at successor worlds. No algorithm halts on all such inputs with the correct yes/no answer.

## Depends on

- [Quantified modal logic $\mathbf{Q}L$](quantified-modal-logic-ql.md) (the predicate syntax, not derivability in that calculus)
- [Kripke model](../kripke-semantics/kripke-model.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../../../TheoryOfComputation/models-of-computation-and-computability/classical-undecidable-problems/wang-tiles/part-02/the-tiling-problem-is-undecidable.md)

## Expansion

The partition lets the proof label classes by grid coordinates, and use fresh unary predicates to express the two grid-successor relations by modal formulas. For instance, $\Diamond(D(x)\wedge Q_H(y))$ represents the horizontal relation. This rewrites the **reduction** for [the unrestricted two-variable fragment](two-variable-quantified-modal-logics-with.md); undecidability of that larger fragment alone would not imply this result. Like that reduction, it starts from tiling $\mathbb N\times\mathbb N$, which is equivalent to the linked tiling problem for the plane, since by compactness both hold exactly when every finite square can be tiled. A tiling yields a model with the same individual domain $\mathbb N\times\mathbb N$ at every world. Conversely, any satisfying expanding-domain model yields a tiling, so the authors obtain the constant-domain cases too. After Theorem 3 they give examples for $\mathbf K$, $\mathbf{K4}$, $\mathbf{S4}$, $\mathbf{K4.3}$, $\mathbf{S4.3}$ and $\mathbf{S5}$. The [single-monadic-letter theorem](two-variable-monadic-quantified-modal-logics-are.md) has a different signature restriction and different logic hypotheses.

## Sources

- R. Kontchakov, A. Kurucz and M. Zakharyaschev, [*Undecidability of first-order intuitionistic and modal logics with two variables*](https://kuag19.github.io/homepage/expfo.pdf), *Bulletin of Symbolic Logic* 11(3), 428–438 (2005), §3, authors’ copy pp. 5–6 (syntax and semantics), Theorem 3 and its proof on p. 8 (partition condition and monadic encoding), examples and constant-domain conclusion on pp. 8–9.
