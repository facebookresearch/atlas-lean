# First-return intensities of a positive heat step

Let $H\ge0$ be self-adjoint, $h>0$ known, $T=e^{-hH}$ and $v$ a unit vector. After each step keep only the component perpendicular to $v$ if testing for a later return; do not renormalize it. Write $Q=I-v\langle v,\cdot\rangle$ with the inner product linear in the second slot. The observations are the squared moduli

$$p_n=\left|\langle v,T(QT)^{n-1}v\rangle\right|^2,\qquad n\ge1.$$

These are first-return **intensities** of a contraction, not the unrestricted moments $\langle v,T^nv\rangle$ or a distribution normalized to have sum one. They determine the spectral probability law of $H$ in $v$, but not the generator on unobserved reducing subspaces.

**Exact range.** Require all $p_n$ finite real and nonnegative. Set $c_n=\sqrt{p_n}$, $a=c_1$ and $d_k=c_{k+2}$ for $k\ge0$. Require $a\in[0,1]$ and require $(d_k)$ to be the moments of a finite positive measure $\nu$ on $[0,1]$; by Hausdorff's moment theorem this holds exactly when $\sum_{j=0}^l(-1)^j\binom lj d_{k+j}\ge0$ for all $k,l\ge0$, a test on the data alone. The measure is unique and need not be normalized. Define, for $e=0,1$,

$$ I_e=\int |s-e|^{-1}\,d\nu(s),\qquad J_e=\int |s-e|^{-2}\,d\nu(s).$$

An atom at the singular endpoint gives an infinite integral, and for the zero measure the integrals are zero. The remaining conditions are

$$I_0\le a,\qquad I_1\le1-a,\qquad \text{and}\qquad (I_0<a\ \text{or}\ J_0=\infty).$$

The first two inequalities alone give the range for an arbitrary positive contraction $0\le T\le I$. The last condition excludes an **eigenvalue** of zero in the visible model (the restriction of $T$ to the closed span of the vectors $T^nv$, $n\ge0$), not spectrum accumulating at zero. The positive-contraction law in $v$ has mass $(1+J_0)^{-1}$ at zero when $I_0=a$ and $J_0<\infty$, and zero otherwise. Its mass at one is $(1+J_1)^{-1}$ when $I_1=1-a$ and $J_1<\infty$, and zero otherwise. For a heat step this latter mass is the probability of zero energy. In particular a return amplitude zero at every step is not a heat record for a unit vector, whereas $p_1=1$, $p_n=0$ for $n>1$ is one.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the heat step $T=e^{-hH}$ of a possibly unbounded $H\ge0$ and the spectral probability laws of $H$ and $T$ in $v$.
- [Moment sequences of positive measures on the cube](../../../harmonic-analysis/integral-transforms/hausdorff-moment-problem/is-positive-moment-configuration.md): $(d_k)$ as the moment sequence of a finite positive measure $\nu$ on $[0,1]$.

## Proof depends on

- [Hausdorff positivity criterion](../../../harmonic-analysis/integral-transforms/hausdorff-moment-problem/hausdorff-positivity.md): the finite-difference test for $(d_k)$.
- [Hausdorff moment determinacy on \[0, 1\]](../../../harmonic-analysis/integral-transforms/moment-problem-for-compactly-supported-measures/measure-eq-of-forall-integral-pow-eq.md): uniqueness of $\nu$ and of the recovered law.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the functional calculus, its composition rule and the logarithm defining the generator.
- [Spectral theorem for bounded self-adjoint operators, multiplication form](bounded-self-adjoint-spectral-multiplica.md): the multiplication model on a cyclic subspace.

## Expansion

A good expansion links:

- the first-return amplitudes as moments of the compression of $T$ to the complement of $v$;
- the renewal identity expressing the moments $\langle v,T^nv\rangle$ through the first-return amplitudes;
- the positivity and contraction criterion for the block operator on $\mathbb C\oplus L^2(\nu)$ built from $a$ and $\nu$;
- the kernels of that block operator and of its complement to the identity, with the masses they give at $0$ and $1$;
- the heat steps as exactly the injective positive contractions.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=116), AMS Graduate Studies in Mathematics 157 (2014), §3.1, Theorem 3.2, (3.29)–(3.30), printed p. 104, for the spectral integral and scalar norm and expectation identities; (3.35), printed p. 105, for the cyclic subspace.

The main result is derived here.
