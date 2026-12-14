# Duistermaat–Hörmander distinguished parametrices

For a properly supported real principal type operator $P \in \Psi^m_{\mathrm{cl}}(X)$ on a bicharacteristically convex manifold $X$ with no trapped null bicharacteristics, each choice of forward or backward orientation on every connected component of $\operatorname{Char}(P)$ determines a unique two-sided parametrix modulo smoothing operators.

**Theorem (Duistermaat–Hörmander).** Let $P \in \Psi^m_{\mathrm{cl}}(X)$ be properly supported of real principal type, assume $X$ is bicharacteristically convex for $P$, and assume no null bicharacteristic remains over a compact subset of $X$. For any orientation assignment $\sigma \colon \pi_0(\operatorname{Char}(P)) \to \{+, -\}$ selecting $C^+$ or $C^-$ on each connected component of $\operatorname{Char}(P)$, let $C^\sigma$ denote the resulting union of oriented flow-outs.

1. **Existence.** There exists a continuous linear operator $E_\sigma \colon C_c^\infty(X) \to \mathcal{D}'(X)$ satisfying

$$
P E_\sigma - I \in \Psi^{-\infty}(X), \qquad E_\sigma P - I \in \Psi^{-\infty}(X),
$$

whose Schwartz kernel $K_{E_\sigma} \in \mathcal{D}'(X \times X)$ obeys

$$
\mathrm{WF}'(K_{E_\sigma}) \subseteq \Delta(T^*X \setminus 0) \cup C^\sigma,
$$

and belongs to $I^{1/2 - m}(X \times X \setminus \Delta, (C^\sigma)')$ off the diagonal.

2. **Uniqueness modulo smoothing.** If $\tilde{E}$ is any left or right parametrix of $P$ whose twisted wavefront relation satisfies $\mathrm{WF}'(K_{\tilde{E}}) \subseteq \Delta \cup C^\sigma$ on $T^*X \setminus 0$, then $\tilde{E} - E_\sigma \in \Psi^{-\infty}(X)$.

For the Klein–Gordon operator $\Box + m^2$ in $\mathbb{R}^n$ with $n \ge 3$, Duistermaat and Hörmander (Section 6.6) note that orienting both components of $\operatorname{Char}(P)$ alike gives the Feynman propagator or its complex conjugate, and orienting them oppositely gives the advanced or retarded fundamental solution.

## Depends on

- [Bicharacteristic convexity and forward/backward flow-out relations](bicharacteristic-convexity-and-distinguished-relations.md)
- [Hörmander's theorem on propagation of singularities](hormander-propagation-of-singularities.md)
- [Pushforward and Schwartz kernel wavefront calculus](../../distributions/wavefront-sets/pushforward-and-kernel-wavefront-calculus.md)

## Proof depends on

- [Bicharacteristic convexity and forward/backward flow-out relations](bicharacteristic-convexity-and-distinguished-relations.md)
- [Hörmander's theorem on propagation of singularities](hormander-propagation-of-singularities.md)
- [Transverse composition calculus for Fourier integral operators](transverse-composition-of-fourier-integral-operators.md)
- [Elliptic parametrix construction](../elliptic-pseudodifferential-operators/elliptic-parametrix-construction.md)

## Sources

- Johannes J. Duistermaat and Lars Hörmander, "Fourier integral operators. II", *Acta Mathematica* **128** (1972), 183–269, Theorem 6.5.3 and Theorem 6.6.1, [DOI: 10.1007/bf02392165](https://doi.org/10.1007/bf02392165).
- Lars Hörmander, *The Analysis of Linear Partial Differential Operators IV: Fourier Integral Operators*, Classics in Mathematics, Springer, 2009, Theorem 26.1.14, [DOI: 10.1007/978-3-642-00136-9](https://doi.org/10.1007/978-3-642-00136-9).
