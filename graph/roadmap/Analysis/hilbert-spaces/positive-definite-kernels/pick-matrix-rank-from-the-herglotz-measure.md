# Rank of a Pick matrix from the support of a Herglotz measure

Take a real $a$, a slope $b\ge0$ and a positive Borel measure $\mu$ on $\mathbb R$ with $\int (1+t^2)^{-1}d\mu(t)<\infty$. In the upper half-plane set

$$
F(z)=a+bz+\int_{\mathbb R}\left(\frac{1}{t-z}-\frac{t}{1+t^2}\right)d\mu(t).
$$

For any $N\ge1$ distinct upper-half-plane nodes $z_1,\ldots,z_N$, the Hermitian Pick matrix

$$
P_{jk}=\frac{F(z_j)-\overline{F(z_k)}}{z_j-\overline{z_k}}
$$

is positive semidefinite. If $m$ is the number of points in the closed support of $\mu$ (put $m=\infty$ for infinite support), then

$$
\operatorname{rank}P=\min\{N,\,m+\mathbf 1_{\{b>0\}}\}.
$$

Thus a positive slope counts as one extra direction, regardless of its magnitude. Infinite support gives positive definiteness for every choice of distinct nodes. The zero measure with $b=0$ gives rank zero, including for real constant $F$.

## Depends on

- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md): the support here consists of real points whose every open neighborhood has positive measure. Its complement is null by the countable basis of the real line.
- [Positive operator on a real or complex inner product space](../../operator-theory/bounded-operators/positive-operator-hilbert.md): for a Hermitian matrix, positive semidefinite means $c^*Pc\ge0$ for every complex column $c$.

## Proof depends on

- [Gram Matrix nonneg](../../not-yet-classified/gram/gram-matrix-nonneg.md): subtract the two representations: the constant and the real regularizer cancel. The divided difference is $b+\int[(t-z_j)(t-\overline{z_k})]^{-1}d\mu(t)$. The kernels are square-integrable since $|t-\overline{z_k}|^{-2}\le C_k/(1+t^2)$ on the line. In particular $c^*Pc=b|\sum_k c_k|^2+\int|\sum_k c_k/(t-\overline{z_k})|^2d\mu(t)$. This is a Gram form; its nullspace consists of vectors annihilating both terms.
- [A polynomial over an integral domain has at most as many roots as its degree](../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md): set $Q(t)=\prod_k(t-\overline{z_k})$ and $p_c(t)=Q(t)\sum_k c_k/(t-\overline{z_k})$. The correspondence $c\mapsto p_c$ is an isomorphism onto the complex polynomials of degree at most $N-1$: evaluating at each $\overline{z_k}$ isolates $c_k$ times a nonzero constant, and both spaces have dimension $N$. Its leading coefficient in degree $N-1$ is $\sum c_k$. As $Q$ has no real zeros, vanishing almost everywhere of the rational function is equivalent by continuity to $p_c$ vanishing on the support. Infinite support forces the zero polynomial. For finite support $S$, $p_c$ must be divisible by $\prod_{t\in S}(X-t)$. If $b>0$ the leading coefficient must vanish as well, lowering the allowed degree by one (a negative degree permits only zero).
- [Rank–nullity theorem](../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md): for finite $m$, the remaining polynomial factor can be chosen in dimension $\max(0,N-m-\mathbf 1_{\{b>0\}})$. This is the nullity of $P$; subtracting it from $N$ gives the rank. For infinite support the nullity is zero.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=133), AMS Graduate Studies in Mathematics 157 (2014), §3.4, Theorem 3.20, (3.94)–(3.96), printed pp. 121–122. The representation and diagonal imaginary-part formula are stated there. The mixed divided-difference Gram form and the exact rank count for arbitrary finite sets of distinct nodes are deductions here.
