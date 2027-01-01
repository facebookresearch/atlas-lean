# Boundary fibers and moments of unitary first returns

Let $U$ be unitary and $v$ a unit vector in a complex Hilbert space, with inner product linear in its second slot. After each application of $U$, test for a return to $\mathbb C v$ and retain only the component perpendicular to that line after a miss. Write $P=v\langle v,\cdot\rangle$, $Q=I-P$. The first-return amplitude and the probability of the first return at step $n\ge1$ are

$$a_n=\langle v,U(QU)^{n-1}v\rangle,\qquad p_n=|a_n|^2.$$

The surviving vector is not renormalized. Assign the remaining probability $1-\sum_{n\ge1}p_n$ to the return time $N=\infty$. Thus a positive nonreturn probability makes $\mathbb E N$ infinite, irrespective of the sum of $np_n$ over finite times.

Use the spectral probability $\mu$ of **$U^*$** at $v$ on $\mathbb T$, that is, $\mu(B)=\|E(B)v\|^2$ for the projection-valued measure $E$ of $U^*$, so the unconstrained amplitudes are $m_n=\langle v,U^nv\rangle=\int\bar\zeta^n\,d\mu(\zeta)$. The first-return function $F(z)=\sum_{n\ge1}a_nz^n$ is characterized by

$$\frac{1}{1-F(z)}=\sum_{n\ge0}m_nz^n=\int_{\mathbb T}\frac{d\mu(\zeta)}{1-z\bar\zeta},\qquad |z|<1.$$

Probability measures on the circle correspond bijectively this way to analytic functions $|F|\le1$ on the disc with $F(0)=0$. The correspondence is for amplitudes; the probabilities alone discard their phases. The return occurs almost surely exactly when $\mu$ is purely singular relative to normalized arclength (including the singular continuous case), equivalently when $F$ is inner: its radial limits, which exist almost everywhere, have modulus one almost everywhere. At **every** $\zeta\in\mathbb T$ one can read off its atomic mass:

$$\mu(\{\zeta\})=\lim_{r\uparrow1}\frac{1-r}{1-F(r\zeta)}.$$

A radial limit $F(r\zeta)\to1$ by itself is not the mass test; the rate matters.

The mean return time is finite exactly when $F$ is a finite Blaschke product (a unimodular constant times finitely many factors $(z-b)/(1-\bar bz)$ with $|b|<1$, its degree being the number of factors counted with multiplicity), equivalently when $\mu$ has finite support. In that case write $d\ge1$ for its degree and $b_1,\ldots,b_d$ for its zeros with multiplicities (at least one is zero). The support is precisely the $d$ points of the boundary fiber $F^{-1}(1)$, each of mass $1/|F'(\zeta)|$. The first two moments give

$$\mathbb E N=d,\qquad \operatorname{Var}(N)=2\sum_{k=1}^{\infty}\left|\sum_{j=1}^d b_j^k\right|^2.$$

In particular $N=d$ almost surely exactly for a spectral law uniform on the vertices of a rotated regular $d$-gon, with a single atom allowed for $d=1$.

## Depends on

- [Projection-valued measures on a Hilbert space](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Fatou's theorem on radial limits](../fatou-radial-limit.md)
- [Lebesgue decomposition theorem](../../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md)
- [Blaschke factors](blaschke-factor.md)
- [Blaschke products](blaschke-product.md)

## Proof depends on

- [Parseval's identity on the circle](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)
- [Herglotz Integral](../../../potential-theory/poisson-integral-formula-on-a-disc/herglotz-integral.md)
- [Jensen's formula](../../entire-functions/value-distribution-and-zeros/jensen-formula.md)
- [Fatou's lemma](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [Radial limits of the Poisson integral](../../../potential-theory/poisson-integral-formula-on-a-disc/tendsto-poisson-integral-radial.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Hardy-space point evaluation as a Taylor series](../hardy-space/hardy-eval-eq-tsum.md)

## Expansion

A good expansion links these prerequisites:

- The disc Herglotz representation: an analytic function on the disc with positive real part and value one at the origin is the integral of $(\zeta+z)/(\zeta-z)$ against a unique Borel probability measure on $\mathbb T$ (Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., §3.4, Theorem 3.19, (3.92)–(3.93), printed pp. 120–121).
- A Borel probability measure on $\mathbb T$ is determined by its Fourier coefficients.
- The Poisson integral of a finite positive Borel measure on $\mathbb T$ converges in measure, as the radius tends to one, to the density of its absolutely continuous part.
- The radial limits of a bounded analytic function $g$ on the disc with $g(0)\ne0$ vanish only on a null set.
- Multiplication by an inner function is an isometry of the Hardy space $H^2$ of the disc.
- The inverse of $I-B$ for a bounded operator of norm less than one, as a norm-convergent Neumann series (Teschl, Problem 2.18, printed p. 88).
- The sum of $\|P_Ke_j\|^2$ over an orthonormal basis equals $\dim K$ for an orthogonal projection $P_K$ (Teschl, Problem 6.10, printed p. 169).
- A rational function of modulus at most one on the disc whose radial limits have modulus one almost everywhere is a unimodular constant times a finite Blaschke product.

## Sources

- F. A. Grünbaum, L. Velázquez, A. H. Werner and R. F. Werner, "Recurrence for discrete time unitary evolutions", *Communications in Mathematical Physics* (2013), doi:10.1007/s00220-012-1645-2, arXiv:1202.3903 (not read; unverified), for the description of the first-return amplitudes through the Schur function of the spectral measure and for the recurrence criterion.

The main result is derived here.
