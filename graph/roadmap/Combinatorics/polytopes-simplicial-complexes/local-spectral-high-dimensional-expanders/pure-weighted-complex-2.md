# Pure weighted simplicial complexes and their face distributions

Let $d$ be a natural number and $X$ a finite family of finite subsets of $\mathbb N$,
closed under taking subsets. Write $X(i)$ for the faces of size $i+1$.
A **pure weighted simplicial complex of dimension $d$** is a
[pure weighted complex of rank $d+1$](pure-weighted-complex-of-rank.md): every face
of $X$ is contained in a face of $X(d)$, and the weighting $\Pi_d$ is a probability
distribution on $X(d)$ giving every such face positive mass. Thus $X(d)$ must be
nonempty. For $d=0$ the top faces are singletons.

The [induced distribution](face-law.md) $\Pi_i$ on $X(i)$, for $-1 \le i \le d$,
samples $\sigma \sim \Pi_d$ and then chooses a uniformly random $(i+1)$-element
subset of $\sigma$. For $\tau \in X(i)$, the [mass formula](face-law-to-real.md) is

$$
\Pi_i(\tau) = \frac{1}{\binom{d+1}{i+1}} \sum_{\sigma \in X(d),\, \sigma \supseteq \tau} \Pi_d(\sigma).
$$

At $i=-1$ this gives [mass one to the empty face](face-law-zero.md); at $i=d$ it
[recovers the given weighting](face-law-top.md). When unspecified, $\Pi_d$ is
[uniform on $X(d)$](uniform-2.md).

## Sources

- I. Oppenheim, "Local spectral expansion approach to high dimensional expanders Part I: Descent of spectral gaps", Discrete & Computational Geometry 59 (2018) 293-330, arXiv:1709.04431.
- I. Dinur, T. Kaufman, "High dimensional expanders imply agreement expanders", FOCS (2017), ECCC TR17-089.
- A. Lubotzky, "High dimensional expanders", Proceedings of the ICM (2018), arXiv:1712.02526.
