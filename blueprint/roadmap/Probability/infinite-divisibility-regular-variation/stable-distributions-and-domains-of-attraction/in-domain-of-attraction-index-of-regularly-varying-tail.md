# Regularly varying tails lie in a stable domain of attraction

Let $\mu$ be a probability measure on $\mathbb{R}$ and $0 < \alpha < 2$. Let $T$ be its [combined tail](../regular-variation/combined-tail.md), $T(x) = \mu((x, \infty)) + \mu((-\infty, -x))$. Suppose that:

- $T$ is [regularly varying](../regular-variation/is-regularly-varying.md) of index $-\alpha$;
- $\mu$ has [tail balance](../regular-variation/has-tail-balance.md) $p$ for some $p \in [0, 1]$.

Define normalizers by $a_n = \inf\{x \ge 0 : T(x) \le 1/n\}$ when this infimum is positive, and $a_n = 1$ otherwise. Define centerings by $b_n = n\int_{[-a_n, a_n]}y\,d\mu(y)$.

**Theorem.** There is a [nondegenerate](is-nondegenerate.md) probability measure $G$, [stable of index $\alpha$](is-stable.md), such that for every bounded continuous $f : \mathbb{R} \to \mathbb{R}$,

$$\int f\,d\bigl(\text{law of } (S_n - b_n)/a_n\bigr) \to \int f\,dG \qquad (n \to \infty),$$

where $S_n$ has law $\mu^{*n}$. In particular $\mu$ is in the [domain of attraction of index $\alpha$](in-domain-of-attraction-index.md).

## Expansion

Statement prerequisites:

- [Combined tail of a measure](../regular-variation/combined-tail.md)
- [Regularly varying function](../regular-variation/is-regularly-varying.md)
- [Tail balance](../regular-variation/has-tail-balance.md)
- [Stable distribution of a given index](is-stable.md)
- [Nondegenerate measure on the real line](is-nondegenerate.md)
- [Domain of attraction of a given index](in-domain-of-attraction-index.md)

Proof prerequisites:

- [Generalized inverse of a regularly varying function](../regular-variation/regularly-varying-generalized-inverse.md)
- [Truncated second moment asymptotic for regularly varying tails](../truncated-moments-of-regularly-varying-tails/truncated-moment-tendsto.md)
- [Lévy–Khintchin representation on the real line](../levy-khintchin.md)
- [Lévy's continuity theorem](../../characteristic-functions/levy-continuity-theorem/levy-continuity-of-char-fun.md)

## Sources

- X. Gabaix, "The granular origins of aggregate fluctuations", NBER Working Paper 15286, August 2009, Appendix A, Theorem 5 (Lévy's theorem, stated after R. Durrett, *Probability: Theory and Examples*, 2nd edition, 1996, p. 153), page 29. The published version, *Econometrica* 79(3):733–772, 2011, <https://doi.org/10.3982/ECTA8769>, was not checked for this statement.
