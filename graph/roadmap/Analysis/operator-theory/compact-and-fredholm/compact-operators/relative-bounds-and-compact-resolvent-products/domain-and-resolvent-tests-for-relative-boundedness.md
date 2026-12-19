# Domain and resolvent tests for relative boundedness

Let $A$ be a closed operator on a separable complex Hilbert space $H$ with nonempty resolvent set $\rho(A)$, and let $B$ be closable (the closure of its graph is an operator graph). For $z\in\rho(A)$ put $R_A(z)=(A-zI)^{-1}$, the bounded inverse from $H$ into $D(A)$. The following are equivalent:

1. $B$ is bounded relative to $A$.
2. $D(A)\subseteq D(B)$.
3. For some $z\in\rho(A)$ the natural composite $BR_A(z)$ is defined on all of $H$ and is bounded there.

When these hold, the third condition holds at every $z\in\rho(A)$ and the relative operator bound is at most $\inf_{z\in\rho(A)}\|BR_A(z)\|$.

## Depends on

- [Relative operator bound](relative-operator-bound.md)
- [Closedness of a partial linear map](../../../spectral-theory/partial-hilbert-operators/closed-partial-linear-map.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [A map between seminormed spaces is linear and continuous if and only if it is linear and bounded](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-iff-continuous.md): apply boundedness from continuity to the full-domain composition; on this domain $B$ agrees with its closure on the range of the resolvent.
- [The operator norm is submultiplicative](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md): the bound for $BR_A(z)$ controls $Bu$ after writing $u=R_A(z)(A-zI)u$.
- [Closedness of a full-domain resolvent product](closedness-of-a-full-domain-resolvent-product.md)
- [First resolvent identity with a left operator factor](first-resolvent-identity-with-a-left-operator-factor.md)

## Expansion


The closedness lemma establishes that the full-domain composite is closed, and the first resolvent identity with a left operator factor transfers boundedness from one resolvent parameter to every other. Attach the closed graph theorem (Teschl, §2.2, Theorem 2.9, p. 75) to deduce boundedness of the closed composite on all of $H$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=170), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.1, Lemma 6.2 and proof, p. 158; §2.2, graph characterization of closability, p. 72, and Theorem 2.9, p. 75; §2.4, (2.69)–(2.71), p. 83, and (2.84), p. 85.
- Pinned Mathlib: [closed graph implies continuity for an everywhere-defined linear map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/Banach.lean#L544-L549) supplies the closed-graph step, not the relative-bound criterion.
