# Spectral laws from pure-reference testing curves

Let $\rho$ be a positive trace-class operator of trace one on a complex separable Hilbert space. Let $v$ be a unit vector, and $P_v$ the orthogonal projection onto its span. In a binary test the effect $0\le M\le I$ accepts the pure reference state. At every known price $t>0$ observe the optimized advantage

$$h(t)=\max_{0\le M\le I}\big(\langle v,Mv\rangle-t\operatorname{tr}(\rho M)\big).$$

Only this number is observed, not a maximizing measurement. The curve determines the scalar spectral law $\mu(B)=\langle v,E_\rho(B)v\rangle$. If $h(t)>0$, the measured pair gives a value of its Stieltjes transform without differentiating:

$$ s=\frac{h(t)}{t},\qquad m(s)=\int_{[0,1]}\frac{d\mu(x)}{s+x}=t.$$

As $t$ runs over the active prices, $s$ runs over all of $(0,\infty)$. The compatible operators are determined up to unitary equivalence on the cyclic subspace of $v$; on its orthogonal complement there is precisely a residual trace constraint. A probability law is realizable if and only if it is purely atomic on $[0,1]$ and its **distinct positive atoms, counted once without their weights**, sum to at most one. The curve is positive exactly at the prices $0<t<T$, where $T=\int_{[0,1]}x^{-1}\,d\mu(x)\in[1,\infty]$ (the integrand is $+\infty$ at $x=0$). For a realizable law with $l$ atoms ($l$ finite or $\aleph_0$) whose distinct positive atoms sum to $S$, the least dimension of a Hilbert space carrying a compatible pair $(\rho,v)$ is $l+\mathbf 1_{\{S<1\}}$, in cardinal arithmetic.

If at most $k\ge1$ spectral sites have positive mass (counting zero if it carries mass), any $2k-1$ distinct prices in $(0,1)$ suffice to identify the law. No preassigned list of at most $2k-2$ positive prices suffices uniformly, even for exactly $k$ strictly positive visible sites in finite dimension. This count identifies visible data, not the entire density operator.

## Depends on

- [Scalar spectral measure of a vector](../spectral-theorem-for-bounded-self-adjoint-operat/exists-spectral-measure.md): the probability law $\mu$ of $v$ for $\rho$, with $m(s)=\langle v,(sI+\rho)^{-1}v\rangle$.

## Proof depends on

- [Holevo–Helstrom theorem](../../../../QuantumInformation/quantum-operations/holevohelstrom-theorem.md): the optimal effect is the positive spectral projection of $P_v-t\rho$, so $h(t)=\operatorname{tr}((P_v-t\rho)_+)$.
- [Hausdorff positivity criterion](../../../harmonic-analysis/integral-transforms/hausdorff-moment-problem/hausdorff-positivity.md): rebuilding $\mu$ from the moments read off $m$ at infinity.

## Expansion

This page keeps the identification of $\mu$ from the curve, with the Stieltjes relation, the cutoff and the realizability criterion. A good expansion gives each other result its own planned page depending on this one:

- the unitary determination of $\rho$ on the cyclic subspace of $v$, with the residual trace constraint $1-S$ on its complement and the least dimension;
- the exact test deciding whether a proposed curve $h$ arises from some pair $(\rho,v)$;
- the sufficiency of any $2k-1$ distinct prices in $(0,1)$ for laws with at most $k$ sites;
- the insufficiency of any preassigned list of at most $2k-2$ prices.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=116), AMS Graduate Studies in Mathematics 157 (2014), §3.1, Theorem 3.2, (3.29)–(3.30), printed p. 104, for the spectral integral and vector-state expectation; Lemma 6.15, (6.28), printed pp. 167–168, for the trace and its computation in an eigenbasis. The identification from testing prices, range, trace budget and sharp sample counts are deductions here.
