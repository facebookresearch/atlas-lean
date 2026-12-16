# Simple modules paired by a semisimple algebra and its commutant

Let $E$ be a finite-dimensional vector space over an algebraically closed field $k$. Suppose $A\subseteq\operatorname{End}_k(E)$ is a unital $k$-subalgebra that is semisimple ($0$ is the only element of $A$ acting as zero on every simple left $A$-module), and let $B=\operatorname{End}_A(E)$ be its commutant. The simple module types of $A$ and $B$ are naturally paired: for representatives $S_i$ of the simple $A$-modules, the multiplicity spaces $T_i=\operatorname{Hom}_A(S_i,E)$ represent all the simple $B$-modules exactly once up to isomorphism, and as an $A\otimes_k B$-module

$$
E\;\cong\;\bigoplus_i S_i\otimes_k T_i.
$$

## Depends on

- [Simple module over a ring](../../simple-module.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Linear map](../../linear-map.md)

## Proof depends on

- [The radical quotient acts as all endomorphisms of the simple modules](../radicals-filtrations-and-indecomposables/radical-quotient-and-simple-modules.md)
- [Canonical decomposition of a finite-dimensional semisimple module](canonical-decomposition-of-a-semisimple-module.md)

## Related results

- [The double centralizer on a faithful semisimple module](double-centralizer-on-a-faithful-semisimple-module.md)
- [The centralizer of a semisimple action is a product of simple algebras](centralizer-of-a-semisimple-action.md)

## Expansion

- Prove that $B=\operatorname{End}_A(E)$ is isomorphic as a $k$-algebra to $\prod_i\operatorname{End}_k(T_i)$, acting on $E\cong\bigoplus_i S_i\otimes_k T_i$ through the second factors (stated without proof in Etingof et al., 2011, §5.18, proof of Theorem 5.18.1, p. 123).

## Sources

Source: P. Etingof et al., [*Introduction to representation theory*](https://math.mit.edu/~etingof/reprbook.pdf), Student Mathematical Library 59, §5.18, Theorem 5.18.1(iii) and the description of the multiplicity spaces in its proof, pp. 122–123. (not read; unverified)
