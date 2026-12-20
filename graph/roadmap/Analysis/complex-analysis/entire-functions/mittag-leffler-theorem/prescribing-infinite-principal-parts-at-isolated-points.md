# Prescribing infinite principal parts at isolated points

Let $U\subseteq\mathbb C$ be open, and let $S\subset U$ be countable with no accumulation point in $U$. At each $p\in S$ prescribe a series

$$P_p(z)=\sum_{m\ge1}\frac{c_{p,m}}{(z-p)^m}$$

that converges for every $z\ne p$ and has infinitely many nonzero coefficients. There is a function $F$ holomorphic on $U\setminus S$ such that $F-P_p$ extends holomorphically across $p$ for every $p\in S$. Thus the entire negative-power part is prescribed, not just the location and type of each singularity.

## Depends on

- [Holomorphic function](../../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md): holomorphy on $U\setminus S$ and holomorphic extension across each $p$.
- [Laurent expansion on an annulus](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/laurent-expansion.md): the principal part consists of the strictly negative powers in the Laurent series centered at $p$.
- [Essential isolated singularity](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/great-picard-theorem/is-essential-isolated-singularity-at.md): an infinite principal part with infinitely many nonzero coefficients gives an essential singularity, not a pole.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): each point of $U$ has a disc contained in $U$ with no point of $S$ other than possibly its center.

## Proof depends on

- [Tail of a geometric series](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md): for finite $S$, simply sum the given parts. Otherwise enumerate $S$ without repetitions as $p_1,p_2,\ldots$. For each $j$, convergence at $p_j+1/(2j)$ bounds the terms $|c_{p_j,m}|(2j)^m$ by some $M_j$. On $|z-p_j|\ge1/j$ the $m$-th term is therefore bounded by $M_j2^{-m}$. Choose a finite truncation $T_j$ that contains a nonzero term and leaves a tail $R_j=P_{p_j}-T_j$ of modulus at most $2^{-j}$ throughout this region. Each $P_{p_j}$ is holomorphic off $p_j$: it is a power series of infinite radius in $1/(z-p_j)$.
- [Principal part with finitely many coefficients](principal-part.md): apply the finite-principal-part Mittag–Leffler theorem **on $U$** to the $T_j$. It gives $G$ holomorphic off $S$ such that $G-T_j$ extends holomorphically across $p_j$.
- [A dominated series of holomorphic functions is holomorphic](../../cauchy-theory/holomorphic-sum-of-dominated-series.md): take $q\in U$ and $r>0$ so that $B(q,2r)\subset U$ meets $S$ only possibly at $q$. For $p_j\ne q$ and $z\in B(q,r)$ one has $|z-p_j|\ge r$. For all sufficiently large $j$, this is at least $1/j$, so the corresponding tails are bounded by $2^{-j}$. Their sum, together with the finitely many earlier terms centered away from $q$, is holomorphic on $B(q,r)$. Hence $F=G+\sum_jR_j$ is holomorphic off $S$, and near $p_k$ its difference from $P_{p_k}$ is $(G-T_k)+\sum_{j\ne k}R_j$, which extends holomorphically there.

## Expansion

Attach the finite-principal-part Mittag–Leffler theorem on an arbitrary open subset of the plane (Theorem 9.4.1, p. 217), which supplies $G$ even when $S$ accumulates at a finite boundary point of $U$.

## Related topics

- [Mittag-Leffler theorem](mittag-leffler.md): the whole-plane theorem uses finite principal parts on a closed discrete subset of $\mathbb C$. It does not allow the prescribed set to accumulate at a finite boundary point of $U$.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=219), v1.10 (November 5, 2026), §9.4. Replacing the pole data of Theorem 9.4.1 (p. 217) by principal parts of essential singularities converging on each punctured plane is posed as an exercise in Exercise 9.4.5, printed p. 219. The reduction by truncation above verifies the exercise.
