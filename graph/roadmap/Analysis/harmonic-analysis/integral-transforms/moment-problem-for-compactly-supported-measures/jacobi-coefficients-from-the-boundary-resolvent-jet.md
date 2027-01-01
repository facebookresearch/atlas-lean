# Half-line Jacobi coefficients from the boundary resolvent at infinity

On complex $\ell^2(\mathbb N_0)$ consider the half-line Jacobi operator with bounded real diagonal $b_j$ and bounded strictly positive bonds $a_j$:

$$
 Je_j=a_{j-1}e_{j-1}+b_j e_j+a_j e_{j+1},\qquad j\ge0,
$$

omitting the first summand at $j=0$. Let $m_k=\langle e_0,J^k e_0\rangle$ be the moments of its boundary spectral measure, and $F_J(z)=\langle e_0,(J-zI)^{-1}e_0\rangle$. Use inner products linear in the second variable. For another such operator $\widetilde J$, place tildes on its data. For each $N\ge1$ the following are equivalent:

1. $(b_j,a_j)=(\widetilde b_j,\widetilde a_j)$ for $0\le j<N$.
2. $m_k=\widetilde m_k$ for $0\le k\le 2N$.
3. $F_J(iy)-F_{\widetilde J}(iy)=o(y^{-(2N+1)})$ as $y\to+\infty$.

More precisely, compare the coefficients in the order $b_0,a_0,b_1,a_1,\ldots$. If the first difference occurs at site $j$, let $p_j=\prod_{i=0}^{j-1}a_i^2$ (empty product one). For a diagonal difference put $k=2j+1$ and $d=p_j(b_j-\widetilde b_j)$; for a bond difference put $k=2j+2$ and $d=p_j(a_j^2-\widetilde a_j^2)$. Then as $|z|\to\infty$,

$$
 F_J(z)-F_{\widetilde J}(z)=-\frac{d}{z^{k+1}}+O_{k,R}(|z|^{-k-2}),\qquad R\ge\max(\|J\|,\|\widetilde J\|)>0.
$$

The moments through $2N$ recover the first $N$ pairs recursively; those through $2N-1$ need not determine $a_{N-1}$.

## Depends on

- [The unit vectors form a Schauder basis of ℓᵖ](../../../banach-spaces/sequence-spaces/schauder-basis-of-p/lp-schauder-basis.md): the coordinate vectors are indexed from zero; $a_j$ joins sites $j$ and $j+1$. The boundary measurements use the single vector $e_0$, not the trace of the operator.
- [Spectral integration against a projection-valued measure](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): for the spectral projection measure $P_J$, the boundary measure is the probability measure $\mu(S)=\langle e_0,P_J(S)e_0\rangle$, supported in $[-\|J\|,\|J\|]$, with $m_k=\int t^k\,d\mu(t)$.
- [Stieltjes transform of a probability measure](../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md): the boundary resolvent is the transform $F_J(z)=\int(t-z)^{-1}d\mu(t)$.
- [Bounded linear operator between normed spaces, and its operator norm](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): gives $\|J\|$ and $\|\widetilde J\|$ in the range of $R$.

## Proof depends on

- [The unilateral shift operator](../../../operator-theory/shift-toeplitz-hankel/unilateral-shift/shift-clm.md) and [Diagonal operator on ℓ²](../../../operator-theory/integral-and-multiplication/diagonal-operators/diagonal-clm.md): writing $J$ through the shift and two diagonal multipliers gives bounded self-adjointness.
- [Number of walks of length $n$ in a graph](../../../../Probability/random-walks/recurrence-and-walks-on-graphs-and-groups/random-walks-on-ramanujan-graphs/walk-count.md): the moments are sums of weights of closed walks from site $0$, here weighted and allowed to stay put.
- [Tail of a geometric series](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md): the Neumann series of the resolvent for $|z|>R$ gives the Laurent expansion of $F_J$ at infinity and its remainder.

## Related topics

- [Compactly supported measures are determined by their moments](ext-of-forall-integral-pow-eq-of-compl-i.md): determines a compactly supported measure from all its moments. The finite prefix here is recovered without first reconstructing the full measure.

## Expansion

A good expansion links:

- The half-line Jacobi operator with bounded real coefficients and its bounded self-adjointness, $J=SD_a+D_aS^*+D_b$ (the two-sided case is Teschl, Problem 2.1, printed p. 76).
- The weighted closed-walk expansion of $\langle e_0,J^le_0\rangle$, with the unique shortest closed walks through a given diagonal entry ($2j+1$ steps) or bond ($2j+2$ steps).
- The Laurent expansion $F_J(z)=-\sum_{l\ge0}m_lz^{-l-1}$ of the boundary resolvent for $|z|>\|J\|$, from the Neumann series (Teschl, §2.4, (2.90), printed p. 85).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=88), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §2.2, Problem 2.1, printed p. 76, for the Jacobi operator with bounded real coefficients (there on the two-sided lattice), and §3.1, (3.45) and (3.48), printed pp. 107–108, for the resolvent and spectral-measure convention.

The main result is derived here.
