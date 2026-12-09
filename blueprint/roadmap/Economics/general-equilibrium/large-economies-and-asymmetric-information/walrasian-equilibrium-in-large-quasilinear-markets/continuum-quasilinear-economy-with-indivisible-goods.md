# Continuum quasilinear economy with indivisible goods

Fix a finite nonempty set $G$ of indivisible goods besides a divisible numeraire. A *bundle* is a subset $S \subseteq G$, and $X = 2^G$ is the finite set of bundles. Let $\Delta_X$ be the simplex of probability distributions on $X$. For $x \in \Delta_X$ write $\tilde x \in [0,1]^G$ for the vector whose coordinate $g$ is the probability $\sum_{S \ni g} x(S)$ that $x$ gives to bundles containing $g$.

A *type* is a utility function $u : X \to \mathbb{R}$ over bundles, measured in units of the numeraire and extended linearly to $\Delta_X$ by $u(x) = \sum_{S} x(S)\, u(S)$; utility is quasilinear in the numeraire. Following the source, the type space $U$ is the Euclidean space $\mathbb{R}^{2^{|G|}-1}$ of the values $u(S)$ of the nonempty bundles, the empty bundle having value $0$, with its Lebesgue $\sigma$-algebra.

An *economy* is a pair $(q, \eta)$ of a supply vector $q \in (0,1)^G$ and a probability measure $\eta$ on $U$. Then:

- an *allocation* is a measurable map $x : U \to \Delta_X$; it is *feasible* when $\int_U \widetilde{x(u)}\, d\eta(u) = q$;
- the *demand* of type $u$ at a price vector $p \in \mathbb{R}^G$ is the set

    $$D(p, u) = \operatorname{arg\,max}_{x \in \Delta_X} \bigl(u(x) - p \cdot \tilde x\bigr)$$

    of distributions supported on the best bundles at prices $p$;

- a *competitive equilibrium* is a pair $(p, x)$ of a price vector $p \in \mathbb{R}^G$ and a feasible allocation $x$ with $x(u) \in D(p, u)$ for every $u \in U$;
- the *welfare* of an allocation is $W(x) = \int_U u(x(u))\, d\eta(u)$; a feasible allocation is *efficient* when no feasible allocation has higher welfare, and $W^*(q)$ is the supremum of $W$ over the feasible allocations of $(q, \eta)$;
- $\eta$ has *full support* when every nonempty open subset of $U$ has positive $\eta$-measure.

Prices may be negative, and no initial ownership of the supply is specified: with quasilinear utility and agents unconstrained in the numeraire, the source treats the initial allocation as immaterial.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. M. Azevedo, E. G. Weyl and A. White, "Walrasian equilibrium in large, quasilinear markets", *Theoretical Economics* 8:281–290, 2013, <https://doi.org/10.3982/TE1060>: Section 3 (model, Theorem 1 and Proposition 1) and the Appendix (Lemmas 1 and 2 and the proofs).
