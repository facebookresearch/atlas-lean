# Strong and weak limits of products of bounded operators

Let $H$ be a separable complex Hilbert space. Let $(S_n)_{n\in\mathbb N}$ and $(T_n)_{n\in\mathbb N}$ be sequences of bounded linear operators on $H$, and let $S,T$ be bounded linear operators on $H$. In the product $S_nT_n$, the factor $T_n$ acts first. The following limits hold:

1. If $S_n\to S$ and $T_n\to T$ both strongly, then $S_nT_n\to ST$ strongly.
2. If $S_n\to S$ weakly and $T_n\to T$ strongly, then $S_nT_n\to ST$ weakly.
3. If $\|S_n-S\|\to 0$ in operator norm and $T_n\to T$ weakly, then $S_nT_n\to ST$ weakly.

Here strong convergence means norm convergence after applying the operators to each fixed $x\in H$. Weak convergence means convergence of each scalar coefficient obtained by pairing the image of $x$ with a fixed $y\in H$.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-linear-operator.md)
- [The operator norm is submultiplicative](../../operator-norm-of-a-bounded-linear-map/operator-norm-submultiplicative.md): composition of bounded operators.
- [Strong operator convergence characterized by weak operator convergence](../../tendsto-apply-iff-tendsto-inner-and-tend.md): the two modes of operator convergence.

## Proof depends on

- [Norm bounds and dense-set tests for strong and weak operator convergence](strong-and-weak-limits-of-bounded-operators.md): the common bound for the operator norms.
- [Normed vector space](../../../../banach-spaces/normed-spaces/normed-space.md): the triangle inequality in the product estimate.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): bounds the scalar coefficient of the error term in the weak limits.
- [Adjoint of a bounded operator between Hilbert spaces](../../operators-on-hilbert-space/adjoints-of-bounded-operators/hilbert-adjoint-operator.md): in the third limit the fixed left factor can be transferred to the test vector.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS, 2014, §1.6, Lemma 1.15(i)–(iii), p. 58; see §1.2, p. 48, for separability and §1.6, (1.49)–(1.51), pp. 55–57, for the convergence conventions.
