# Divisor induction in arithmetic Riemann–Roch

Let $K$ be a number field with ring of integers $\mathcal O_K$, and let
$\pi \colon \mathcal X \to \operatorname{Spec}\mathcal O_K$ be a regular arithmetic surface
of generic genus $g \ge 1$. For an Arakelov admissible Hermitian line bundle
$\overline{\mathcal L}$ on $\mathcal X$, the induction step compares its Faltings arithmetic
Euler characteristic with that of a twist. For an effective Cartier divisor
$j \colon E \hookrightarrow \mathcal X$, put $\mathcal L(E) = \mathcal L \otimes \mathcal O_{\mathcal X}(E)$.
The short exact sequence for the step is

$$
0 \longrightarrow \mathcal L \longrightarrow \mathcal L(E)
\longrightarrow j_*\bigl(\mathcal L(E)|_E\bigr) \longrightarrow 0.
$$

## Expansion

Separate the effect of the sequence on determinants of cohomology from the calculation of
their arithmetic degrees. For the image of a section, track the metric on the restriction
term and use residue adjunction to compare the change in degree with the change in the
Arakelov intersection expression. Account for horizontal primes that are not sections,
vertical components and the freedom to scale admissible metrics. The reduction to these steps
must cover arbitrary line bundles, without assuming that the generic fibre has a rational point.

## Depends on

- [Regular arithmetic surface](regular-arithmetic-surface.md), for horizontal and vertical divisors
- [Effective Cartier ideal sheaves](../../../schemes-and-morphisms/ideal-sheaves-closed-subschemes-and-divisors/is-effective-cartier.md), for the ideal cutting out $E$
- [Admissible Hermitian line bundles and Arakelov divisors](admissible-hermitian-line-bundle-on-arithmetic-surface.md), for the twists and their metrics
- [The Faltings arithmetic Euler characteristic](faltings-arithmetic-euler-characteristic.md)
- [Invariance of the Arakelov pairing under linear equivalence](invariance-of-arakelov-pairing-under-linear-equivalence.md), for the pairing on line bundles

## Proof depends on

- [The Faltings metric on the determinant of cohomology](faltings-determinant-metric.md), for twisting by points on the complex fibres
- [Arakelov–Faltings arithmetic adjunction formula](faltings-adjunction-formula.md), for the section case and the distinction from a general horizontal prime

The reduction and the other divisor cases are part of the expansion above.

## Sources

- Gerd Faltings, *Calculus on arithmetic surfaces*, Annals of Mathematics (2) 119 (1984), no. 2,
  387–424, <https://doi.org/10.2307/2007043>, Theorems 1 and 3 (not read; unverified).
- Serge Lang, *Introduction to Arakelov Theory*, Springer, 1988,
  <https://doi.org/10.1007/978-1-4612-1031-3>, Chapter V, §2, Theorem 2.1 (not read; unverified).
