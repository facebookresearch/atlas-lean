# Finite-chaos truncated generator and alternating continued-fraction resolvent bounds

Truncating the generator to the chaoses of degree at most $m$ gives, for the second-chaos vector $\mathfrak{n}$, lower bounds at odd $m$ and upper bounds at even $m$ on $\langle \mathfrak{n}, (\mu - \mathcal{L})^{-1}\mathfrak{n} \rangle$, which converge monotonically to it.

For $\mu > 0$, let $\mathfrak{n} \in \mathcal{H}_2$ be the second-chaos vector of Cannizzaro–Erhard–Toninelli (3.4), let $I_{\le m}$ be the orthogonal projection onto the chaoses of degree at most $m$, and let $\mathfrak{h}^m$ solve $(\mu - I_{\le m} \mathcal{L} I_{\le m})\mathfrak{h}^m = \mathfrak{n}$.

**Lemma (Cannizzaro–Erhard–Toninelli, Lemma 3.1).** For every $n \in \mathbb{N}$,

$$
\langle \mathfrak{n}, \mathfrak{h}^{2n+1} \rangle \le \langle \mathfrak{n}, (\mu - \mathcal{L})^{-1}\mathfrak{n} \rangle \le \langle \mathfrak{n}, \mathfrak{h}^{2n} \rangle;
$$

the odd terms increase, the even terms decrease, and both converge to the middle term.

## Depends on

- [Yau's variational formula for resolvents of generators with antisymmetric drift](variational-formula-for-antisymmetric-generator-resolvents.md)
- [Wiener–Itô Fock-space decomposition of the 2D Burgers and AKPZ generators](fock-space-generator-decomposition.md)

## Proof depends on

- [Yau's variational formula for resolvents of generators with antisymmetric drift](variational-formula-for-antisymmetric-generator-resolvents.md)
- [Wiener–Itô Fock-space decomposition of the 2D Burgers and AKPZ generators](fock-space-generator-decomposition.md)

## Sources

- G. Cannizzaro, D. Erhard, and F. Toninelli, *The stationary AKPZ equation: logarithmic superdiffusivity*, Comm. Pure Appl. Math. 76 (2023), 3044–3103, Section 3, Lemma 3.1 and (3.6)–(3.9), [Wiley](https://doi.org/10.1002/cpa.22108).
- L. A. Haunschmid-Sibitz, *Scaling Limits and Critical Phenomena in Interacting Particle Systems*, PhD thesis, TU Wien (2024), Chapter 3 (joint with D. De Gaspari), pp. 85–118, Section 3.3, [TU Wien](https://repositum.tuwien.at/handle/20.500.12708/201133).
