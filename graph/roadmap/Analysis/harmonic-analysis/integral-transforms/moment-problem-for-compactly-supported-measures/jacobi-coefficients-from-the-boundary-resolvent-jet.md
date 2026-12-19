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
- [Spectral integration against a projection-valued measure](../../../operator-theory/spectral-theory/spectral-integration-against-a-pvm.md): for the spectral projection measure $P_J$, the boundary measure is $\mu(S)=\langle e_0,P_J(S)e_0\rangle$. Once bounded self-adjointness is established below, $\mu$ is a probability measure supported in $[-\|J\|,\|J\|]$, and spectral integration gives $m_k=\int t^k\,d\mu(t)$.
- [Stieltjes transform of a probability measure](../../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md): the boundary resolvent is the transform $F_J(z)=\int(t-z)^{-1}d\mu(t)$, so its Laurent coefficients at infinity have the **negative** moment sign.

## Proof depends on

- [The unilateral shift operator](../../../operator-theory/shift-toeplitz-hankel/unilateral-shift/shift-clm.md): extend $a,b$ by zero to all negative indices on $\mathbb Z$. The crossing bond $a_{-1}$ is then zero, so both the nonnegative and the negative coordinate subspaces are invariant for the two-sided rule. On their orthogonal sum the operator has blocks $J$ and zero. To check bounded self-adjointness directly on the half-line, write $S e_j=e_{j+1}$ for the isometric shift.
- [Diagonal operator on ℓ²](../../../operator-theory/integral-and-multiplication/diagonal-operators/diagonal-clm.md): with diagonal multipliers $D_a,D_b$, the formula on coordinate vectors is $J=SD_a+D_a S^*+D_b$. The two shift terms are adjoints and $D_b$ is self-adjoint because the coefficients are real. The sum is bounded on the whole space with $\|J\|\le 2\|a\|_\infty+\|b\|_\infty$, and equality with the coordinate rule extends from finite sequences by density. This is the indicated half-line restriction, with no wraparound or left neighbor at zero.
- [Number of walks of length $n$ in a graph](../../../../Probability/random-walks/random-walks-on-ramanujan-graphs/walk-count.md): here walks on the nonnegative sites may stay put as well as move to a neighbor, and are weighted rather than merely counted. A stay at $h$ has weight $b_h$ and either traversal of the bond $(h,h+1)$ has weight $a_h$. Starting with the empty walk at zero of weight one, induction on $l$ shows that coordinate $i$ of $J^le_0$ is the sum of products of weights over length-$l$ walks from $0$ to $i$: the coordinate formula appends the final step in exactly one way for each choice of last edge or stay. Each sum is finite. In particular $m_l$ is this sum over closed walks based at zero. A closed walk using a stay at $j$ has length at least $2j+1$; at equality it goes straight up to $j$, stays once, and goes straight down. Its weight is $p_j b_j$. A closed walk crossing the bond $(j,j+1)$ must come back across it; its minimum length is $2j+2$, with the unique straight out-and-back walk of weight $p_j a_j^2$. Going farther requires more steps.
- [Bounded linear operator between normed spaces, and its operator norm](../../../operator-theory/bounded-operators/bounded-linear-operator.md): this walk description is already an inversion algorithm. Given the earlier pairs, let $D_j(c)$ be the finite matrix on sites $0,\ldots,j$ with diagonal $b_0,\ldots,b_{j-1},c$ and internal bonds $a_0,\ldots,a_{j-1}$. Put $h_l(D)=(D^l)_{00}$. Removing the one shortest walk that contains the new coefficient gives

$$
 b_j=\frac{m_{2j+1}-h_{2j+1}(D_j(0))}{p_j},\qquad
 a_j=\sqrt{\frac{m_{2j+2}-h_{2j+2}(D_j(b_j))}{p_j}}.
$$

In the first formula the boundary at $j$ discards no walk of length $2j+1$, and setting its diagonal to zero removes precisely the contribution of its one possible stay. In the second, deleting the bond to $j+1$ discards exactly the straight crossing and return. Positivity of the actual bonds ensures $p_j>0$ and fixes the sign of the root. Iterating from $j=0$ proves recovery from moments through $2N$. Conversely, any closed walk of length at most $2N$ can use neither a stay at $N$ nor a bond beyond $N-1$; it therefore depends only on the first $N$ pairs. The same shortest-walk argument for the first difference gives $m_l-\widetilde m_l=0$ for $l<k$ and $m_k-\widetilde m_k=d$.
- [Tail of a geometric series](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md): for $|z|>R$ the series for $(I-J/z)^{-1}$ converges in operator norm: summability follows by the geometric majorant, and multiplication of the partial sums by $I-J/z$ leaves an error tending to zero on either side. Taking the $e_0$ coefficient of $-z^{-1}(I-J/z)^{-1}$ yields $F_J(z)=-\sum_{l\ge0}m_l z^{-l-1}$. The tail after $l=k$ is bounded in modulus by $R^{k+1}/(|z|^{k+2}(1-R/|z|))$. Subtracting the two expansions proves the first-difference formula, with remainder at most $4R^{k+1}|z|^{-k-2}$ for $|z|\ge2R$.

If the moments agree through $2N$ this gives $O_R(R^{2N+1}y^{-2N-2})$ along the positive imaginary axis for fixed $N$. Conversely, if $l\le2N$ were the first differing moment, multiplying the resolvent difference by $(iy)^{l+1}$ would give the nonzero limit $-(m_l-\widetilde m_l)$, contradicting the stated little-$o$ bound. For sharpness take $b_j=0$ and $a_j=1$ at every site, and in the second operator change only $a_{N-1}$ to $2$. The moments below $2N$ are unchanged, but the second operator’s moment at $2N$ exceeds the first one’s by $2^2-1=3$. Thus a whole positive bond can remain undetected through order $2N-1$.

## Related topics

- [Compactly supported measures are determined by their moments](ext-of-forall-integral-pow-eq-of-compl-i.md): determines a compactly supported measure from all its moments. The finite prefix here is recovered without first reconstructing the full measure.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=88), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §2.2: bounded self-adjointness of the **two-sided** Jacobi rule for bounded real coefficients is posed as an exercise in Problem 2.1, printed p. 76. The half-line transfer is shown above. Invertibility of the identity plus a strict contraction is posed as an exercise in the first bullet of Problem 2.18, printed p. 88; the geometric-series argument here uses it with the contraction $-J/z$. See §2.4, (2.90), printed p. 85, for the bounded-operator resolvent expansion, and §3.1, (3.45) and (3.48), printed pp. 107–108, for the resolvent and spectral-measure convention. The local walk identities, recursive recovery, imaginary-axis equivalence, and hidden-bond example are deductions here.
