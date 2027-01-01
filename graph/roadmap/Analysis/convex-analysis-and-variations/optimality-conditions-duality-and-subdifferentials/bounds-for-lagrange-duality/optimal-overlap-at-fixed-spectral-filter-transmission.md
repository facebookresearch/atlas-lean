# Optimal overlap at fixed spectral-filter transmission

Let $A$ be self-adjoint on a complex Hilbert space, and let $x,y$ be unit vectors. Filter $x$ by $f(A)$, where $f$ is a complex Borel function on the real line with $|f|\le1$. At prescribed transmission $p=\|f(A)x\|^2\in[0,1]$, let $J(p)$ be the maximum of $|\langle y,f(A)x\rangle|$. For $p>0$ the best squared overlap of the **normalized** output with the target is $F(p)=J(p)^2/p$. Only scalar spectral multipliers are allowed, not arbitrary contractions on spectral multiplicity spaces.

Let $P_A$ be the projection-valued measure of $A$ and $\mu(B)=\|P_A(B)x\|^2$ the spectral probability of $x$. The cyclic subspace of $x$ is the closed span of the vectors $P_A(B)x$ over Borel sets $B$; it is identified with $L^2(\mu)$ by sending $h$ to $h(A)x$ for bounded Borel $h$. In this cyclic model, in which $x$ is the constant one, let $g$ represent the orthogonal projection of $y$ onto the cyclic subspace of $x$. Write $K=|g|$, $M=\int K^2\,d\mu$, $q=\mu(K>0)$ and use $\mathbb E$ for integration against $\mu$. For $0<p<q$ there is a unique $a>0$ such that

$$p=\mathbb E\min(1,K/a)^2,\qquad J(p)=\mathbb E[K\min(1,K/a)].$$

Every maximizing filter on this range is, $\mu$-almost everywhere, a common unit phase times $(g/K)\min(1,K/a)$, taken as zero on $K=0$. For $q\le p\le1$ one has $J(p)=\mathbb E K$. If $q>0$, the filter must then equal a common unit phase times $g/K$ on $K>0$; its values on $K=0$ are arbitrary subject to $|f|\le1$ and $\int_{K=0}|f|^2d\mu=p-q$. If $q=0$, every feasible filter is optimal and $J$ is identically zero. At $p=0$ one must have $f=0$ $\mu$-almost everywhere. Changes invisible to $\mu$ do not affect the optimization.

The entire curve $J$ determines **precisely the probability law of $K$**, including its atoms; conversely this law determines the curve. In particular the curve need not locate large amplitudes at any particular spectral values, nor determine the phase of $g$. The small-transmission limit of $F(p)$ is $M$. If $M>0$, it is attained at positive transmission exactly for

$$0<p\le M/\|K\|_\infty^2,$$

where the upper endpoint is zero for unbounded $K$. More quantitatively, suppose the tail $S(u)=\mu(K>u)$ is eventually positive and regularly varying of index $-\alpha$ for $\alpha>2$, meaning $S(hu)/S(u)\to h^{-\alpha}$ for each $h>0$. Then

$$ M-F(p)\ \sim\ \frac{2}{(\alpha-1)(\alpha-2)}\frac{M}{p}\, S\!\left(\sqrt{M/p}\right)\qquad(p\downarrow0).$$

Here $M$ may be less than one because a part of the target lies outside the cyclic subspace.

## Depends on

- [Multiplication operator on $L^2$](../../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)

## Proof depends on

- [The cyclic subspace of a vector for a projection-valued measure is unitarily equivalent to $L^2$ of its spectral measure](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/cyclic-subspace-of-a-vector-and-its-l2-model.md): $f(A)x$ corresponds to $f$, and $\langle y,f(A)x\rangle=\int\overline g\,f\,d\mu$.
- [Equality in $|\int h\,d\mu|\le\int|h|\,d\mu$ forces a common phase almost everywhere](../../../banach-spaces/sequence-spaces/lp-norm-examples/equality-in-the-triangle-inequality-for-a-complex-integral.md): with $h=\overline gf$, for the phase of a maximizing filter.
- [Maximizing $\mathbb E[Kv]$ over amplitudes $0\le v\le1$ with $\mathbb E v^2=p$](optimal-amplitudes-at-a-fixed-second-moment.md): with $v=|f|$, for $J(p)$ and the maximizers, attained on every range of $p$.
- [The law of a nonnegative square-integrable variable is determined by its truncated second moments $\mathbb E\min(a^2,K^2)$](../../../../Probability/distributions/distribution-functions/characterization-of-distribution-functions/law-of-a-nonnegative-variable-from-truncated-second-moments.md): for recovery of the law of $K$ from the truncated second moments.
- [Equality in the Cauchy–Schwarz inequality in $L^2(\mu)$ holds exactly for linearly dependent functions](../../../banach-spaces/sequence-spaces/lp-norm-examples/equality-in-the-cauchy-schwarz-inequality-in-l2.md): for the bound $F(p)\le M$ and, when $M>0$, its attainment exactly on $0<p\le M/\|K\|_\infty^2$.
- [Tail integrals of a nonincreasing regularly varying function of index $-\alpha$ with $\alpha>m+1$](../../../../Probability/infinite-divisibility-regular-variation/truncated-moments-of-regularly-varying-tails/karamata-tail-integrals-of-a-nonincreasing-regularly-varying-function.md): with $m=0,1$, for the two integrated tails.
- [The integral from upper level sets](../../../../MeasureTheory/integration/layer-cake-formula/integral-from-upper-level-sets.md): applied to $(K-a)_+$ and $(K^2-a^2)_+$, for the upper excess moments.
- [Ratio limit of a regularly varying function](../../../../Probability/infinite-divisibility-regular-variation/regular-variation/ratio-tendsto.md): for the regular-variation comparison of $S(a)$ with $S(\sqrt{M/p})$.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for the small-transmission limit.

## Expansion

- Check the spectral calculus and the cyclic subspace with its multiplication representation against [Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*][teschl2014mathematical], 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.1, Theorem 3.2, (3.29)–(3.30), printed p. 104, and (3.35), (3.37)–(3.38), printed pp. 105–106.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=116), AMS Graduate Studies in Mathematics 157 (2014), §3.1, Theorem 3.2, (3.29)–(3.30), printed p. 104, for the spectral calculus and its norm identity; (3.35) and (3.37)–(3.38), printed pp. 105–106, for the cyclic subspace and its multiplication representation.
- The main result is derived here.

[teschl2014mathematical]: https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf
