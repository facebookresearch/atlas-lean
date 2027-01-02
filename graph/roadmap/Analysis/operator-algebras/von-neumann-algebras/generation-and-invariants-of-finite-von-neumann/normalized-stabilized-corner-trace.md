# The normalized trace on a finite corner of the stabilized free group algebra

Let $M$ be the commutant of the right translations on $\ell^2(\mathbb N\times\mathbb F_2)$. Let $p\in M$ be a projection with $0<d(p)<\infty$, where $d$ is the [projection trace](stabilized-projection-trace.md). Write $u_k=\delta_{(k,e)}$ for the unit vector at the group identity in copy $k$, and take inner products linear in the second argument.

For every $T$ in the corner $pMp=\{pXp:X\in M\}$ the series in

$$
\tau_p(T)=\frac{1}{d(p)}\sum_{k\in\mathbb N}\langle u_k,T u_k\rangle
$$

converges absolutely. The resulting functional is complex-linear and ultraweakly continuous. It is a normalized positive trace: $\tau_p(p)=1$, $\tau_p(T^*T)$ is real and nonnegative, and $\tau_p(ST)=\tau_p(TS)$ for all $S,T\in pMp$.

## Depends on

- [Stabilized right-translation commutant](stabilized-right-translation-commutant.md)
- [Projection trace](stabilized-projection-trace.md)
- [Compression by a projection](../isomorphism-of-free-group-factors/compression.md)
- [Ultraweak topology from series of operator coefficients](ultraweak-topology-by-vector-series.md)

## Proof depends on

- [Cauchy–Schwarz](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md) for the diagonal series and the absolute convergence needed to interchange matrix indices.

## Expansion

Separate the convergence and normalization checks from cyclicity. For cyclicity, track the matrix coefficients under right translation and justify the reindexing of the product series. For continuity, use square-summable vectors in the ambient Hilbert space.

## Sources

- The convergence, normalization, positivity, cyclicity and ultraweak continuity of this functional are derived here from the coordinate formula.
