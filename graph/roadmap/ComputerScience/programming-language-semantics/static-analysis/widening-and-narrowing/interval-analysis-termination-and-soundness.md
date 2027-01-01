# Termination and soundness of interval analysis with widening and narrowing

Let $V$ be a finite set of variables. The complete lattice $D$ of integer boxes has a single least element $\bot_V$ for the empty box. Every other box assigns a nonempty integer interval to each variable, ordered by inclusion in each coordinate. A tuple with an empty component represents $\bot_V$. For $V=\varnothing$ the empty assignment is distinct from $\bot_V$.

Use standard interval widening $\nabla$ (no thresholds) in each coordinate of nonempty boxes, with $\bot_V$ neutral on either side. For $B\le A$ put $A\mathbin{\Delta}B=\bot_V$ if $B=\bot_V$; otherwise apply standard interval narrowing at every coordinate, replacing only infinite endpoints of $A$ by the corresponding endpoints of $B$.

Then $\nabla$ is a widening for arbitrary inputs and $\Delta$ is a narrowing on ordered pairs. Moreover, in any run $A_{n+1}=A_n\mathbin{\Delta}B_n$ with $B_n\le A_n$ there are at most $2|V|+1$ strict decreases.

Let $F:D\to D$ be monotone. The unguarded iteration

$$
X_0=\bot_V,\qquad X_{n+1}=X_n\mathbin{\nabla}F(X_n)\quad(n\ge 0)
$$

stabilizes at a box $P$ with $F(P)\le P$. Starting there, the iteration

$$
Y_0=P,\qquad Y_{n+1}=Y_n\mathbin{\Delta}F(Y_n)\quad(n\ge 0)
$$

is well defined and eventually constant. For every $n\ge 0$,

$$
\operatorname{lfp}(F)\le F(Y_n)\le Y_{n+1}\le Y_n.
$$

Let the collecting semantics be the least fixed point $\operatorname{lfp}(G)$ of a monotone map $G:C\to C$ on a complete lattice $C$. If $\gamma:D\to C$ is monotone and $G(\gamma(X))\le\gamma(F(X))$ for all $X\in D$, then $\operatorname{lfp}(G)\le\gamma(Y_n)$ for all $n\ge 0$, including the widening result $Y_0$.

## Depends on

- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md)
- [Least fixed point of a monotone map](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md)
- [Interval abstract domain and Galois insertion](../../abstract-interpretation/numerical-abstract-domains/interval-abstract-domain-and-galois-connection.md)
- [Threshold widening operator on intervals](../../abstract-interpretation/widening-narrowing-and-policy-iteration/threshold-widening-operator.md)
- [Widening for arbitrary input sequences](arbitrary-input-widening.md)
- [Narrowing on ordered pairs of bounds](narrowing-on-ordered-pairs.md)
- [Narrowing on nested integer intervals](interval-narrowing.md)

## Proof depends on

- [Termination and precision of threshold widening](../../abstract-interpretation/widening-narrowing-and-policy-iteration/termination-and-precision-of-threshold-widening.md)
- [Unguarded widening reaches a pre-fixed point](unguarded-widening.md)
- [Interval narrowing precludes an infinite strict descent](interval-narrowing-descent.md)
- [Narrowing from a pre-fixed point of a monotone map](narrowing-from-a-prefixed-point.md)
- [Concretization-only soundness of abstract interpretation](../../abstract-interpretation/foundations-and-reduced-products/concretization-only-abstract-interpretation-soundness.md)

## Expansion

Isolate the strict-step bound for componentwise narrowing, including the separate empty box. Use it to pass from single intervals to the ordered-pair contract on boxes, then combine the two iterations with the concrete soundness bound.

## Sources

The combined statement for arbitrary monotone transfers and the explicit strict-step bound are derived here. Theorem 13.40 below concerns a particular interval interpreter with a guarded widening loop.

- T. Nipkow and G. Klein, [*Concrete Semantics with Isabelle/HOL*](https://concrete-semantics.org/concrete-semantics.pdf), Springer, authors' revision of 21 January 2026, §13.5.5, Lemma 13.25, p. 247, and §§13.9.1–5, pp. 271–278: pointwise operations, the separate bottom, preservation of pre-fixed points, collecting semantics (Lemma 13.39), the tuple measure (13.5) and termination (Theorem 13.40).
- P. Cousot and R. Cousot, [*Abstract interpretation: a unified lattice model for static analysis of programs by construction or approximation of fixpoints*](https://cs.nyu.edu/~pcousot/publications.www/CousotCousot-POPL-77-ACM-p238--252-1977.pdf), POPL 1977, §§9.3.4–9.4, pp. 248–249: narrowing conditions and the two phases on integer intervals.
- G. Gange, J. A. Navas, P. Schachte, H. Søndergaard and P. J. Stuckey, [*Dissecting Widening: Separating Termination from Information*](https://jorgenavas.github.io/papers/isolated-widening-APLAS19.pdf), APLAS 2019, §2, pp. 3–5 of the authors' copy, Definition 1 and (2)–(5): transfer soundness, arbitrary inputs, the unguarded iteration and interval widening.
