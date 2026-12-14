# Hash-then-PRF composition from a computational universal hash

Let $H \colon \mathcal{K}_H \times \mathcal{M} \to \mathcal{X}$ be a keyed hash function and $F \colon \mathcal{K}_F \times \mathcal{X} \to \mathcal{T}$ a keyed function, all sets finite, the key sets and $\mathcal{T}$ nonempty. The [composition](prf-uhf.md) $F'((k_h, k_f), m) = F(k_f, H(k_h, m))$ has independent uniform keys. Let $D$ be a distinguisher with coins in a finite nonempty set that makes at most $Q \ge 1$ oracle queries on every run, and let $m_0 \in \mathcal{M}$. Then

$$\mathrm{PRFadv}(F', D) \le \mathrm{PRFadv}(F, B_F) + \frac{Q^2}{2}\,\Pr[\text{$B_H$ wins the pair collision game for $H$}],$$

where $\mathrm{PRFadv}$ is the [PRF advantage](../pseudorandom-functions/prf-advantage.md), $B_F$ is the [PRF adversary](prf-reduction.md) that runs $D$ with a uniform hash key and answers each query $m$ by its own oracle at $H(k_h, m)$, and $B_H$ is the [pair adversary](pair-of-batch.md) that runs the [collision finder](collision-finder.md) of $D$ (the list of $D$'s queries against a lazily sampled random function) and outputs two entries of that list chosen uniformly, with $m_0$ in place of a missing entry. In the pair collision game, a uniform key $k_h$ is drawn and $B_H$ wins when its two messages are distinct and $H(k_h, \cdot)$ maps them to the same value.

## Sources

- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023, Theorem 7.7, inequality (7.19), with Lemma 7.1 for the pair adversary.
- M. N. Wegman and J. L. Carter, "New Hash Functions and Their Use in Authentication and Set Equality", Journal of Computer and System Sciences 22(3), 1981.
