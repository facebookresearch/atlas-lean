# The commutator map of an operator on a nonzero Hilbert space is bounded by twice its distance to each scalar, and reflections in lines are unitary test operators

Let $H$ be a nonzero complex Hilbert space whose inner product is conjugate-linear in its first entry and linear in its second, let $\mathcal B(H)$ be the bounded operators on $H$ with the operator norm, and let $T\in\mathcal B(H)$. The commutator map $D_T:\mathcal B(H)\to\mathcal B(H)$, $D_T(X)=TX-XT$, has norm $\|D_T\|=\sup_{\|X\|\le1}\|TX-XT\|$. For a unit vector $x$, let $P_x$ be the orthogonal projection onto $\mathbb Cx$ and $R_x=2P_x-I$.

**Lemma.**

1. For every $c\in\mathbb C$ and every $X\in\mathcal B(H)$, $\|TX-XT\|\le2\|T-cI\|\,\|X\|$; hence $\|D_T\|\le2\|T-cI\|$.
2. For every unit vector $x$, $R_x$ is self-adjoint with $R_x^2=I$, so it is unitary and $\|R_x\|=1$; hence $\|TR_x-R_xT\|\le\|D_T\|$.

Together, $\sup_{\|x\|=1}\|TR_x-R_xT\|\le\|D_T\|\le2\inf_{c\in\mathbb C}\|T-cI\|$.

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): the norms on $\mathcal B(H)$ and of $D_T$.
- [Orthogonal projection onto the line of a unit vector](../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md): $P_xy=\langle x,y\rangle x$.
- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)

## Proof depends on

- [The operator norm is submultiplicative](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md), for $\|(T-cI)X\|$ and $\|X(T-cI)\|$.
- [Adjoint of a bounded operator between Hilbert spaces](../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md), for the self-adjointness of $P_x$ and $R_x$.

## Expansion

- Formalize both parts of the lemma.

## Sources

- Derived here.
