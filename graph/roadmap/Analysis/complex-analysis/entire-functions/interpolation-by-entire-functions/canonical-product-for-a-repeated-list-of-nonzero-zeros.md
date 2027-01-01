# Canonical product for a repeated list of nonzero zeros

Let $(a_j)_{j\ge1}$ be a list of nonzero complex numbers, finite, possibly empty, or infinite with $|a_j|\to\infty$. Repetitions are allowed. Use the elementary factors $E_k(w)=(1-w)\exp(\sum_{i=1}^k w^i/i)$. Then

$$P(z)=\prod_{j}E_j(z/a_j)$$

converges uniformly absolutely on compact subsets of $\mathbb C$ and defines an entire function with $P(0)=1$. At each $a\in\mathbb C$ its order of vanishing is the number of occurrences of $a$ in the list, including order zero if absent. The empty product is one.

## Depends on

- [Entire functions](../growth-of-entire-functions-along-continua/entire.md)
- [Multiplicity of a root of $f = w$](../value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Elementary factors for products with prescribed zeros](../../weierstrass-products-on-open-sets/elementary-factor.md)
- [Compact-uniform absolute convergence of a product of holomorphic functions](../../weierstrass-products-on-open-sets/holomorphic-product-and-zeros.md)

## Proof depends on

- [Disc estimate for the deviations of elementary factors from one](../../weierstrass-products-on-open-sets/unit-disc-factor-estimate.md): use the bound and the simple zero at the prescribed point.
- [Continuous maps on a compact space are bounded](../../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md): apply this to the inclusion and to the finitely many early deviations.
- [The geometric series of a real ratio of modulus less than one](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)
- [Weierstrass M-test](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md)
- [Uniform convergence tests for products of complex-valued functions](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/uniform-convergence-tests-for-complex-products.md): item 2, from the bounded uniform sum of absolute deviations to the positive product.
- [Compact-uniform absolute convergence of a product of holomorphic functions](../../weierstrass-products-on-open-sets/holomorphic-product-and-zeros.md): apply the zero test also to the tail after the last occurrence of a given point.
- [Factorization at a zero of a holomorphic function](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/factorization-at-a-holomorphic-zero.md)
- [Addition law for the complex exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md)
- [Value of the complex exponential at zero](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/value-of-the-complex-exponential-at-zero.md)

## Expansion

Check the construction against the cited theorem. On a compact set bound the tail deviations by $2^{-(j+1)}$ once $|a_j|$ is at least twice a positive radius containing the set. Separate a finite prefix containing all copies of a given zero before counting its order.

## Sources

Derived here with index $j$ at position $j$. For the construction see Jiří Lebl, *Guide to Cultivating Complex Analysis*, v1.10, §8.2.1, Definition 8.2.1 and Lemma 8.2.3, p. 200, and Theorem 8.2.4, p. 201.
