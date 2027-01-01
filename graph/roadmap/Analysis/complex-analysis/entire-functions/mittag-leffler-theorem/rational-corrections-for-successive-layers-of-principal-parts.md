# Rational corrections for successive layers of principal parts

Let $U\subseteq\mathbb C$ be open and let $S\subset U$ be countable with no limit point in $U$. For each $p\in S$ prescribe a nonzero principal part $P_p(z)=\sum_{j=1}^{d_p}c_{p,j}(z-p)^{-j}$ with $c_{p,d_p}\ne0$. Take a compact exhaustion $(K_n)_{n\ge1}$ of $U$ with $K_n\subseteq\operatorname{int}K_{n+1}$ and such that each component of $\widehat{\mathbb C}\setminus K_n$ meets $\widehat{\mathbb C}\setminus U$. Set $K_0=\varnothing$ and group the prescribed principal parts by the first compact set containing their pole:

$$S_n=S\cap(K_n\setminus K_{n-1}),\qquad h_n(z)=\sum_{p\in S_n}P_p(z).$$

One can take $R_1=0$ and choose rational functions $R_n$, with all poles in $\widehat{\mathbb C}\setminus U$, such that for every $n\ge2$,

$$|h_n(z)-R_n(z)|<2^{-n}\qquad(z\in K_{n-1}).$$

Then $\sum_{n\ge1}(h_n-R_n)$ converges uniformly absolutely on compact subsets of $U\setminus S$. Its sum has a meromorphic extension to $U$ with precisely the poles in $S$ and principal part $P_p$ at each $p$.

## Depends on

- [Principal part with finitely many coefficients](principal-part.md): only the negative-power terms at the specified center are prescribed.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): the compact sets exhaust $U$; every compact subset is contained in some stage.
- [Interior of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md): each compact stage lies in the interior of the next.
- [Chordal distance on the Riemann sphere](../../../../Dynamics/complex-dynamics/fatou-components-of-rational-maps/chordal-dist.md): the components and allowed poles of the corrections are taken in the Riemann sphere, including infinity.
- [Rational Functions](../../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/holonomic-d-modules-and-regular-riemann-hilbert/regular-singular-connections/rational-functions.md): the corrections are rational functions on the sphere, holomorphic throughout the given open set.
- [Meromorphic function on a region](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/meromorphic-function-on-a-region.md): meromorphy is local, so it applies on each component of the open set $U$.
- [Isolated singularity, removable singularity, pole and essential singularity](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/isolated-singularity-and-its-types.md): for the poles of the extension and its principal part at each $p$.

## Proof depends on

- [Every infinite subset of a compact space has a limit point](../../../../Topology/compactness/compact-implies-limit-point-compact.md): each $S_n$ is finite: infinitely many distinct points in $K_n$ would accumulate in $K_n\subset U$.
- [The principal part is analytic away from its pole](principal-part-analytic-at.md): the finite sum $h_n$ is holomorphic on a neighborhood of $K_{n-1}$ because its poles are in $S_n$.
- [Runge’s theorem with prescribed pole locations](../../cauchy-theory/meromorphic-functions-on-the-riemann-sphere/rational-approximation-with-prescribed-poles/runge-approximation-with-prescribed-poles.md): for $n\ge 2$, the allowed pole set $\widehat{\mathbb C}\setminus U$ meets every component of $\widehat{\mathbb C}\setminus K_{n-1}$, including the component containing infinity. The approximation of $h_n$ on $K_{n-1}$ with tolerance $2^{-n}$ gives $R_n$.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): if a compact subset of $U\setminus S$ lies in $K_j$, all terms after $j$ have absolute values bounded there by the summable tail $2^{-n}$. The finite initial sum has no poles on that compact set.
- [Locally uniform limits of holomorphic functions are holomorphic](../../cauchy-theory/locally-uniform-limit-of-holomorphic.md): at $p\in S_j$, take a neighborhood inside $\operatorname{int}K_{j+1}$ meeting $S$ only at $p$. The tail starting at $j+2$ converges there to a holomorphic function. In the finite initial sum, subtracting $P_p$ removes the sole singular term, so the prescribed principal part is unchanged.

## Related topics

- [Mittag-Leffler theorem for a sequence of poles with polynomial principal parts](mittag-leffler-2.md): the whole-plane theorem for poles tending to infinity uses polynomial corrections and describes all solutions up to an entire summand. Here a rational correction may have a finite pole outside the open set.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=218), v1.10 (November 5, 2026), §9.4, proof of Theorem 9.4.1, pp. 217–218: the layers of the pole set, exterior rational corrections, geometric tail and recovery of the principal part. The exhaustion is Lemma 9.2.5, p. 213; the prescribed-pole approximation is Theorem 9.2.3, p. 212.
