# Optimal overlap at fixed spectral-filter transmission

Let $A$ be self-adjoint on a complex Hilbert space, and let $x,y$ be unit vectors. Filter $x$ by $f(A)$, where $f$ is a complex Borel function on the real line with $|f|\le1$. At prescribed transmission $p=\|f(A)x\|^2\in[0,1]$, let $J(p)$ be the maximum of $|\langle y,f(A)x\rangle|$. For $p>0$ the best squared overlap of the **normalized** output with the target is $F(p)=J(p)^2/p$. Only scalar spectral multipliers are allowed, not arbitrary contractions on spectral multiplicity spaces.

Let $\mu$ be the spectral probability of $x$. In the cyclic model $L^2(\mu)$ in which $x$ is the constant one, let $g$ represent the orthogonal projection of $y$ onto the cyclic subspace of $x$. Write $K=|g|$, $M=\int K^2\,d\mu$, $q=\mu(K>0)$ and use $\mathbb E$ for integration against $\mu$. For $0<p<q$ there is a unique $a>0$ such that

$$p=\mathbb E\min(1,K/a)^2,\qquad J(p)=\mathbb E[K\min(1,K/a)].$$

Every maximizing filter on this range is, $\mu$-almost everywhere, a common unit phase times $(g/K)\min(1,K/a)$, taken as zero on $K=0$. For $q\le p\le1$ one has $J(p)=\mathbb E K$. If $q>0$, the filter must then equal a common unit phase times $g/K$ on $K>0$; its values on $K=0$ are arbitrary subject to $|f|\le1$ and $\int_{K=0}|f|^2d\mu=p-q$. If $q=0$, every feasible filter is optimal and $J$ is identically zero. At $p=0$ one must have $f=0$ $\mu$-almost everywhere. Changes invisible to $\mu$ do not affect the optimization.

The entire curve $J$ determines **precisely the probability law of $K$**, including its atoms; conversely this law determines the curve. In particular the curve need not locate large amplitudes at any particular spectral values, nor determine the phase of $g$. The small-transmission limit of $F(p)$ is $M$. If $M>0$, it is attained at positive transmission exactly for

$$0<p\le M/\|K\|_\infty^2,$$

where the upper endpoint is zero for unbounded $K$. More quantitatively, suppose the tail $S(u)=\mu(K>u)$ is eventually positive and regularly varying of index $-\alpha$ for $\alpha>2$, meaning $S(hu)/S(u)\to h^{-\alpha}$ for each $h>0$. Then

$$ M-F(p)\ \sim\ \frac{2}{(\alpha-1)(\alpha-2)}\frac{M}{p}\, S\!\left(\sqrt{M/p}\right)\qquad(p\downarrow0).$$

Here $M$ may be less than one because a part of the target lies outside the cyclic subspace.

## Depends on

- [Multiplication operator on $L^2$](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md): multiplication by an essentially bounded function acts on a square-integrable vector by pointwise multiplication. The cyclic subspace here is the closed span of the spectral projections of $x$. Its model identifies filters up to $\mu$-null changes; one may use a Borel representative and redefine it to be zero outside the modulus bound on any exceptional null set.

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): the spectral integral gives $\|f(A)x\|^2=\int |f|^2d\mu$, where $\mu(B)=\|P_A(B)x\|^2$. Sending indicators $\mathbf1_B$ to $P_A(B)x$ and extending by this isometry identifies $L^2(\mu)$ with the cyclic subspace. Only the projection of $y$ onto this subspace pairs with $f(A)x$. With the inner product linear in its second argument the overlap is therefore $|\int\bar g f\,d\mu|$. Every $p$ is feasible, for instance by a constant filter of modulus $\sqrt p$. For any amplitude $0\le v=|f|\le1$ the triangle inequality bounds the overlap by $\mathbb E Kv$, with equality by choosing the target phase. When that upper bound is positive, equality requires $\bar g f$ to have a single phase wherever nonzero: rotate its integral to the positive real axis and integrate the nonnegative difference between modulus and real part.
- [Lower bounds on the dual function](le-dual-function-iff.md): use the upper-bound version of the multiplier argument (equivalently negate the objective). At $a>0$, the maximum of $kv-av^2/2$ over $0\le v\le1$ for $k\ge0$ is attained only at $v_a(k)=\min(1,k/a)$, by completing the square. Thus for a competitor at transmission $p$,

$$\mathbb E Kv\le\mathbb E[Kv_a(K)-a v_a(K)^2/2]+ap/2,$$

with equality only if the two amplitudes agree almost everywhere. The function $p(a)=\mathbb E v_a(K)^2$ is continuous by the [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), since the integrands are bounded by one, with limits $q$ at zero and zero at infinity. It is strictly decreasing wherever its value is strictly between zero and $q$: at such a value the set $0<K<a$ has positive measure, where further increase of $a$ strictly reduces the amplitude. This proves existence and uniqueness of the multiplier for $0<p<q$ and the asserted optimum and phases. For $p\ge q$ simply use $Kv\le K$; equality forces $v=1$ on $K>0$. If $q<1$, all surplus transmissions can be realized, even when the zero set is an atom: use constant squared modulus $(p-q)/(1-q)$ there. If $q=1$ there is no surplus. These arguments also give the endpoint cases in the statement.

**Inverting the curve.** From the measured values define $D(a)=\sup_{0\le p\le1}(J(p)-ap/2)$ for $a>0$. Optimizing without the transmission constraint gives $D(a)=\mathbb E[Kv_a(K)-a v_a(K)^2/2]$. For fixed $k$ this integrand is $k-a/2$ when $k\ge a$ and $k^2/(2a)$ when $k<a$. It has derivative $-v_a(k)^2/2$ on both sides and at $a=k>0$, bounded in absolute value by $1/2$. Differentiating under the integral yields

$$Q(a):=-2a^2D'(a)=\mathbb E\min(a^2,K^2),\qquad S(a)=\frac{Q'_+(a)}{2a}.$$

The second equality follows by right differentiation: the integrand has right derivative $2a\,\mathbf1_{K>a}$, dominated locally by $2(a+1)$. Left differentiation instead gives $2a\,\mu(K\ge a)$; the difference recovers each positive atom. The mass at zero is $1-\lim_{a\downarrow0}S(a)$. Thus there is no differentiability assumption on the amplitude law. This inversion and the forward formulas prove the exact equivalence between laws and curves.

**Attaining the limiting fidelity.** Cauchy–Schwarz gives $J(p)^2\le Mp$. If $M>0$ and $p>0$, equality holds exactly at filters proportional to $g$ almost everywhere with proportionality factor of modulus $\sqrt{p/M}$. The modulus cap on such a filter is exactly the stated threshold. As $p\downarrow0$ its multiplier $a$ tends to infinity when $q>0$. Set $N(a)=\mathbb E[K\min(a,K)]$. On this branch $p=Q(a)/a^2$, $J(p)=N(a)/a$ and $F(p)=N(a)^2/Q(a)$. Both $Q,N$ increase to $M$, so the limit is $M$. For $M=0$ it follows directly from $J=0$.

**Size of the deficit.** Put $d_Q=M-Q(a)$ and $d_N=M-N(a)$. Integrating nonnegative tails gives

$$d_Q=2\int_a^\infty uS(u)\,du,\qquad d_N=\int_a^\infty(2u-a)S(u)\,du.$$

Indeed the corresponding pointwise differences are $(K^2-a^2)_+$ and $K(K-a)_+$. To evaluate these integrals divide by $a^2S(a)$ and substitute $u=av$. Uniform integrable domination for $v\ge1$ follows directly from monotonicity and doubling: choose $2<\beta<\alpha$. For sufficiently large $s$, $S(2s)/S(s)\le2^{-\beta}$. Iteration on $2^j\le v<2^{j+1}$ gives $S(av)/S(a)\le2^\beta v^{-\beta}$. Dominated convergence now gives $d_Q\sim [2/(\alpha-2)]a^2S(a)$ and $d_N\sim [2/(\alpha-2)-1/(\alpha-1)]a^2S(a)$. Since $a^2S(a)\to0$ (it is bounded by $\mathbb E[K^2\mathbf1_{K>a}]$), using $Q(a)=M-d_Q\to M>0$ gives the following exact remainder, of magnitude at most $2(d_N+d_Q)^2/M$ for all sufficiently large $a$:

$$ M-F(p)=2d_N-d_Q-(d_N-d_Q)^2/(M-d_Q)\sim\frac{2a^2S(a)}{(\alpha-1)(\alpha-2)}.$$

Finally $a/\sqrt{M/p}=\sqrt{Q(a)/M}\to1$. For two arguments with ratio tending to one, their tails have ratio tending to one: squeeze by the tails at fixed multiplicative factors $1\pm\varepsilon$ and then let $\varepsilon\downarrow0$. Substitution proves the small-$p$ equivalent with the asserted constant.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=116), AMS Graduate Studies in Mathematics 157 (2014), §3.1, Theorem 3.2, (3.29)–(3.30), printed p. 104, for the spectral calculus and its norm identity; (3.35) and (3.37)–(3.38), printed pp. 105–106, for the cyclic subspace and its multiplication representation. The fixed-transmission optimization, the curve-to-law inversion, the attainment threshold and the regularly varying deficit are deductions here.
