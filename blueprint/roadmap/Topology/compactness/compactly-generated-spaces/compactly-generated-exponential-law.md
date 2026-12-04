# The exponential law for compactly generated spaces

For $X,Y,Z\in\mathsf{CG}_u$, currying is a natural homeomorphism

$$
[X\times_kY,Z]_k\cong[X,[Y,Z]_k]_k.
$$

In particular, evaluation $[Y,Z]_k\times_kY\to Z$, $(f,y)\mapsto f(y)$, is continuous, and $-\times_kY$ is left adjoint to $[Y,-]_k$.

## Proof sketch

Vogt's compact-Hausdorff test category satisfies the product and evaluation axioms. Test an adjoint map on compact Hausdorff probes into $X$ to obtain its continuity; test evaluation on a compact probe into $[Y,Z]_k\times_kY$ and use its two coordinate maps and the diagonal of the probe. The evaluation universal property identifies curry and uncurry as continuous inverse maps between the k-mapping spaces. This is exactly the compact-Hausdorff example of Theorem 3.6.

## Depends on

- [Kified product](kified-product.md)
- [Compact open k mapping space](compact-open-k-mapping-space.md)

## Proof depends on

- [Compact generation coreflection](compact-generation-coreflection.md)
- [K product universal property](k-product-universal-property.md)

## Sources

- R. M. Vogt, Convenient categories of topological spaces for homotopy theory, Archiv der Mathematik 22 (1971), 545–555. — [checked source](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Vogt71.pdf), Theorem 3.6 and proofs of (3.4)–(3.5), pp. 550–551; Theorem 5.1(a), p. 554.
