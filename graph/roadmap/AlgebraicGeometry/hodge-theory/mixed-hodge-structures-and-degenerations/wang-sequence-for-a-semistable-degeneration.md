# Wang sequence for a semistable degeneration

Let $f:\mathcal X\to\Delta$ be a proper flat holomorphic map onto the
complex unit disc from a smooth complex manifold of dimension $n+1$,
$n\ge 0$. Assume that $f$ is smooth off $0$, that $X_0=f^{-1}(0)$ is a
reduced simple normal crossings divisor, and that $f$ is projective or
$\mathcal X$ is Kähler.

Put $\Delta^*=\Delta\setminus\{0\}$ and $U=\mathcal X\setminus X_0$.
Choose $t\in\Delta^*$ and write $X_t=f^{-1}(t)$. Use rational singular
cohomology, zero in negative degrees. Put $V^q=H^q(X_t)$ and let $T_q$ be
transport in fibre cohomology once counterclockwise around zero. Assume
the $T_q$ are unipotent and put $N_q=\log T_q$, using the finite logarithm
series in $T_q-I$.

According to [D. R. Morrison, *The Clemens–Schmid exact sequence and applications* (§1, pp. 108–110)][morrison1984clemens] (not read; unverified),
the Wang sequence of $U\to\Delta^*$ gives the following short exact
sequence of rational vector spaces in each integer degree $q$:

$$
0\longrightarrow V^{q-1}/N_{q-1}V^{q-1}
\xrightarrow{\ \bar w_{q-1}\ } H^q(U)
\xrightarrow{\ \rho_q\ } \ker N_q\longrightarrow 0.
$$

Here $\rho_q$ is restriction to $X_t$. Write $\mathcal V^j$ for the local
system of fibre cohomology in degree $j$. The Wang map $w_j:V^j\to H^{j+1}(U)$
is the quotient map followed by $\bar w_j$. In the cohomological Serre
spectral sequence, $\bar w_j$ is the inclusion of the first filtration
step, using the positive loop to identify $H^1(\Delta^*;\mathcal V^j)$
with the coinvariants $V^j/(T_j-I)V^j=V^j/N_jV^j$.

## Depends on

- [Semistable degeneration](semistable-degeneration-and-steenbrink-complex.md)
- [Fibre monodromy and local coefficients](../../../Topology/algebraic-topology/spectral-sequences/local-coefficient-monodromy.md)
- [Cohomological Serre spectral sequence](../../../Topology/algebraic-topology/spectral-sequences/cohomological-serre-spectral-sequence.md)
- [Truncated rational logarithm](../limiting-hodge-structures/truncated-rational-log.md)
- [Exactness of sequences of groups](../../../Algebra/modules/exact-sequence-groups.md)

## Proof depends on

- [Local products for smooth proper submersions](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/submersions/local-products-for-smooth-proper-submersions.md)
- [Cohomology with local coefficients](../../../Topology/algebraic-topology/homology-cohomology/cohomology-with-local-coefficients.md)

## Expansion

- The cohomological Wang sequence of a fibre bundle over the circle.
- Equality of the kernels and images of $T_j-I$ and $\log T_j$ for unipotent $T_j$.

## Sources

For the Wang sequence in the construction of the Clemens–Schmid maps:

- [C. H. Clemens, *Degeneration of Kähler manifolds* (Duke Math. J. 44, 1977, §§4–5)][clemens1977degeneration] (not read; unverified).
- [D. R. Morrison, *The Clemens–Schmid exact sequence and applications* (Ann. of Math. Stud. 106, 1984, §1, pp. 108–110)][morrison1984clemens] (not read; unverified).
- [C. A. M. Peters and J. H. M. Steenbrink, *Mixed Hodge Structures* (Springer, 2008, §11.3, Theorem 11.43)][petersSteenbrink2008] (not read; unverified).

[clemens1977degeneration]: https://doi.org/10.1215/S0012-7094-77-04410-6
[morrison1984clemens]: https://doi.org/10.1515/9781400881659-009
[petersSteenbrink2008]: https://doi.org/10.1007/978-3-540-77017-6
