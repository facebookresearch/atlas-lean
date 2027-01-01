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

- [Trace-class operators on an arbitrary Hilbert space](../../spectral-theory/trace-class-and-traces/trace-class-operators.md): the trace norm is $\|A\|_1=\operatorname{tr}|A|$.
- [The trace-class ideal and its basis-independent cyclic trace](../../spectral-theory/trace-class-and-traces/trace-class-ideal-and-cyclic-trace.md)
- [Spectral theorem for compact normal operators](../../spectral-theory/compact-normal-hilbert-basis.md)

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

A good expansion links:

- A page stating the layer-cake expansions $R_0=\sum_ma_mP_m$ and $URU^*=\sum_ma_mQ_m$, with $P_m$ the projection onto $\operatorname{span}\{e_1,\ldots,e_m\}$ and $Q_m$ the projection onto the span of the images of the first $m$ eigenvectors of $R$, both converging in trace norm.
- A page stating that two orthogonal projections $P,Q$ of rank $m$ satisfy $\|Q-P\|_1\le2\sqrt{m(m-\operatorname{tr}(PQ))}$.
- A page stating the prefix-loss bound $\sum_{i\le m}r_i-\sum_{j\le m}\langle e_j,Se_j\rangle\ge a_m\bigl(m-\operatorname{tr}(P_mQ_m)\bigr)$.
- A page stating the deficit identity $D=\sum_mb_m\bigl(\sum_{i\le m}r_i-\sum_{j\le m}\langle e_j,Se_j\rangle\bigr)$.
- A page stating that $R_0$ lies in the trace-norm closure of the unitary orbit of $R$, using [an infinite-dimensional separable Hilbert space admits a Hilbert basis indexed by $\mathbb{N}$](../../../hilbert-spaces/separable-hilbert-spaces/exists-hilbert-basis-nat.md).
- A page stating that $URU^*=R_0$ exactly when $U$ maps each positive eigenspace of $R$ onto the matching eigenspace of $R_0$ and $\ker R$ onto $\ker R_0$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=179), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §6.3, Lemma 6.15, printed pp. 167–168, for the setting: trace-class operators and their trace.

The main result is derived here.
