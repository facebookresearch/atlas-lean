# Mutual coherence bounds the restricted isometry constant

A unit-column dictionary $D$ with mutual coherence $\mu = \mu(D)$ satisfies the restricted isometry property of order $s \ge 1$ with constant $\delta_s \le (s - 1)\mu$, bridging frame incoherence directly to RIP sparse recovery.

Let $d \ge 1$, $m \ge 2$, and $1 \le s \le m$, and let $D \in \mathbb{R}^{d \times m}$ have unit-norm columns with mutual coherence $\mu = \mu(D)$. Suppose $(s - 1)\mu < 1$.

Then for every $s$-sparse vector $z \in \mathbb{R}^m$ ($\|z\|_0 \le s$),

$$
\bigl(1 - (s - 1)\mu\bigr)\|z\|_2^2 \le \|D z\|_2^2 \le \bigl(1 + (s - 1)\mu\bigr)\|z\|_2^2.
$$

In particular, $D$ satisfies the restricted isometry property of order $s$ with constant $\delta = (s - 1)\mu$.

**Proof.** Let $S = \operatorname{supp}(z)$ with $|S| \le s$. Expanding $\|Dz\|_2^2 = \sum_{i \in S} z_i^2 + \sum_{i, j \in S,\, i \ne j} z_i z_j \langle d_i, d_j \rangle$ and applying $|\langle d_i, d_j \rangle| \le \mu$ together with $2 |z_i z_j| \le z_i^2 + z_j^2$ gives

$$
\left|\|Dz\|_2^2 - \|z\|_2^2\right| \le \mu \sum_{i \in S} \sum_{j \in S \setminus \{i\}} |z_i| |z_j| \le \mu (|S| - 1) \sum_{i \in S} z_i^2 \le (s - 1)\mu \|z\|_2^2.
$$

## Depends on

- [Mutual coherence of a unit-norm dictionary or frame](mutual-coherence-of-a-unit-norm-frame.md)
- [The restricted isometry property of order $s$ with constant $\delta$](../../../../Analysis/approximation-theory/sparse-recovery-under-the-restricted-isometry-pr/has-rip.md)

## Proof depends on

- [Mutual coherence of a unit-norm dictionary or frame](mutual-coherence-of-a-unit-norm-frame.md)
- [The restricted isometry property of order $s$ with constant $\delta$](../../../../Analysis/approximation-theory/sparse-recovery-under-the-restricted-isometry-pr/has-rip.md)

## Sources

- S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser, 2013, Proposition 6.2 (bounding restricted isometry constants via mutual coherence). <https://doi.org/10.1007/978-0-8176-4948-7>
