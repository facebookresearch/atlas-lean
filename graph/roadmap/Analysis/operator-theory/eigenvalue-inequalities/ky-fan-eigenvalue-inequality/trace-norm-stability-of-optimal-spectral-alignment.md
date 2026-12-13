# Trace-norm stability of optimal spectral alignment

Let $H$ be a separable infinite-dimensional complex Hilbert space. Let $K$ be an injective compact positive operator with simple eigenvalues $k_1>k_2>\cdots>0$ and corresponding orthonormal basis $(e_j)$. For a positive trace-class operator $R$, list its positive eigenvalues $r_1\ge r_2\ge\cdots$ with multiplicities, padding with zeros if its rank is finite. In the infinite-rank case these numbers list only the positive spectrum, even if $R$ has a kernel. Let $R_0e_j=r_je_j$, $a_j=r_j-r_{j+1}$ and $b_j=k_j-k_{j+1}>0$.

Among all unitary images $S=URU^*$,

$$
 \sup_U\operatorname{tr}(KS)=\sum_{j\ge1}k_j r_j.
$$

More precisely, if $D=\sum_j k_jr_j-\operatorname{tr}(KS)$, then for every integer $J\ge1$,

$$
 \|S-R_0\|_1\le 2\sqrt{D\sum_{j=1}^J\frac{j a_j}{b_j}}+2\sum_{j>J}j a_j.
$$

Thus **every maximizing sequence of images** converges to $R_0$ in trace norm, whether or not $R_0$ is an image. The supremum is attained if and only if $R$ has finite rank or has zero kernel. In those cases the maximizing unitaries are exactly the ones mapping each positive eigenspace of $R$ onto the span of the $e_j$ with that eigenvalue, and the kernel onto $\ker R_0$. No choice of basis inside a repeated eigenspace is required. In all cases $R_0$ is the unique maximizer in the trace-norm closure of the orbit.

## Depends on

- [Trace-class operators on an arbitrary Hilbert space](../../spectral-theory/trace-class-operators.md): the trace norm is $\|A\|_1=\operatorname{tr}|A|$; in particular $\sum_j r_j=\|R\|_1$. The positive eigenvalues decrease to zero for infinite rank. Do not insert kernel vectors before positive eigenvectors when forming $R_0$.
- [Prefix sum of a finite real sequence](eig-pref-sum.md): write $P_m$ for the orthogonal projection onto $e_1,\ldots,e_m$. The loss of the $m$th prefix sum relative to this prescribed subspace is $d_m=\sum_{i\le m} r_i-\operatorname{tr}(P_m S)$.

## Proof depends on

- [The trace-class ideal and its basis-independent cyclic trace](../../spectral-theory/trace-class-ideal-and-cyclic-trace.md): trace-class operators are compact and form a two-sided ideal. Thus $S=URU^*$ is compact, $P_mS$ and $KS$ are trace class, and their traces may be computed in any orthonormal basis, including a basis completed by kernel vectors.
- [Spectral theorem for compact normal operators](../../spectral-theory/compact-normal-hilbert-basis.md): choose orthonormal positive eigenvectors $(v_i)$ of $S$ in the listed order. In finite rank extend the list by a basis of its kernel; in infinite rank its closed span is $(\ker S)^\perp$, which need not be all of $H$. Let $Q_m$ be the projection onto the first $m$ listed vectors. The weights $t_i=\|P_m v_i\|^2$ lie in $[0,1]$ and sum to at most $m$ by Bessel’s inequality applied to each $e_j$, $j\le m$. In the basis trace $\operatorname{tr}(P_m S)=\sum_i r_i t_i$, any omitted kernel vectors contribute zero. Hence

$$
 d_m=\sum_{i\le m}r_i(1-t_i)-\sum_{i>m}r_i t_i
 \ \ge\ (r_m-r_{m+1})\sum_{i\le m}(1-t_i)=a_m\big(m-\operatorname{tr}(P_m Q_m)\big)\ge0.
$$

Here $\sum_{i>m}t_i\le\sum_{i\le m}(1-t_i)$ still holds when the listed eigenvectors are incomplete. The argument uses no artificial identification of the two kernels.
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md): sum nonnegative series in either order. Since $k_j=\sum_{m\ge j} b_m$, $\sum_j k_jr_j=\sum_m b_m\sum_{j\le m}r_j$. Likewise in the $e_j$ basis, $\operatorname{tr}(KS)=\sum_j k_j\langle e_j,S e_j\rangle=\sum_m b_m\operatorname{tr}(P_m S)$. The terms in both series are nonnegative and both sums are at most $\|K\|\|R\|_1$. The product is trace class: multiplying the summable rank-one eigenvector expansion of $S$ by $K$ gives a series with total trace norm bounded by $\|K\|\sum r_j$. The difference is the exact deficit $D=\sum_m b_m d_m\ge0$.

Since $\sum_m m a_m=\sum_i\sum_{m\ge i}a_m=\sum_i r_i<\infty$, the expansions $S=\sum_m a_m Q_m$ and $R_0=\sum_m a_m P_m$ converge in trace norm: each rank-$m$ orthogonal projection has trace norm $m$. On each listed eigenvector the telescoping sum has the correct eigenvalue and it vanishes on any omitted kernel. Rotation inside a multilevel tie cannot affect the sum, since $a_m=0$ at each break inside the tie.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): for two rank-$m$ projections, $\|Q_m-P_m\|_2^2=2(m-\operatorname{tr}(P_m Q_m))$ by expanding the Hilbert–Schmidt square in their finite-dimensional joint span. The difference has rank at most $2m$, so Cauchy–Schwarz on its singular values gives $\|Q_m-P_m\|_1\le 2\sqrt{m(m-\operatorname{tr}(P_m Q_m))}$. Alternatively the triangle inequality gives $2m$. Apply the first estimate for $m\le J$, the second thereafter, in the trace-norm series for $S-R_0$. Using $a_m(m-\operatorname{tr}(P_m Q_m))\le d_m$ and another Cauchy–Schwarz estimate gives

$$
 \sum_{m\le J}a_m\sqrt{m(m-\operatorname{tr}(P_m Q_m))}
 \le\sum_{m\le J}\sqrt{m a_m/b_m}\sqrt{b_m d_m}
 \le\sqrt{\sum_{m\le J}m a_m/b_m}\sqrt{D}.
$$

This proves the stated bound, with no division by $a_m$. First choosing $J$ large to control the summable tail, then taking $D\to0$ with $J$ fixed, gives trace-norm convergence to $R_0$.
- [Testing the Schatten norm with two orthonormal families](../testing-the-schatten-norm-with-two-orthonormal-families.md): the upper bound really is a supremum. In finite rank, map a positive eigenbasis of $R$ to the first coordinate vectors and extend the isometry by a unitary on the two infinite-dimensional orthogonal complements. In infinite rank, for each $n$ map the first $n$ positive eigenvectors of $R$ to $e_1,\ldots,e_n$ and extend arbitrarily to a unitary $U_n$ on the complements (both have countably infinite dimension). The two images $U_nRU_n^*$ and $R_0$ coincide on those first $n$ vectors, and their positive remainders each have trace norm $\sum_{j>n}r_j$. Thus the trace-norm distance is at most $2\sum_{j>n}r_j$, tending to zero. The pairing is continuous in this norm: expanding a trace-class difference in singular vectors gives $|\operatorname{tr}(KA)|\le\|K\|\sum_j s_j(A)=\|K\|\|A\|_1$. This yields a maximizing sequence and proves the supremum formula.

If a unitary attains equality, take $D=0$ and $J\to\infty$ to get $S=R_0$. Conversely this equality suffices. In infinite rank $R_0$ has no kernel, so if $R$ has one there can be no such unitary. With zero kernel the ordered positive eigenvectors on both sides are full bases and a matching unitary exists. The description of all maximizing unitaries now follows by intertwining each eigenspace, including the zero eigenspace; it covers $R=0$ as well. Finally any point in the trace-norm orbit closure with optimal pairing is approximated by images whose deficits tend to zero, hence must itself be $R_0$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=179), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §6.3, Lemma 6.15, printed pp. 167–168, for the basis formula for the trace. Identifying the trace of an orthogonal projection with its rank is posed as an exercise in Problem 6.10, printed p. 169; only the finite-rank case is used here, by summing the diagonal in an adapted basis. The alignment supremum, quantified trace-norm stability, construction of a maximizing sequence and classification of attainment are deductions here.
