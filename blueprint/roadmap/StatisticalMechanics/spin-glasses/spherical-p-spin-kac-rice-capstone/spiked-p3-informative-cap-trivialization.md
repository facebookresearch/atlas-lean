# Informative-cap trivialization of the spiked 3-spin landscape above lambda_c(3)

In the spiked spherical $3$-spin landscape, the informative-cap complexity $S_G(m)$ is nonpositive for every $\lambda > 0$ on $m \ge m_c$, and crossing $\lambda_c(3) = \sqrt{2/3}$ creates a unique zero-complexity signal-aligned correlation $m_*(\lambda)$ free of exponential spurious extrema.

Consider the rank-one spiked spherical $3$-spin landscape on the unit sphere $S^{N-1}(1)$ in the Ben Arous–Mei–Montanari–Nica normalization

$$
f(\sigma) = \lambda\, \langle \sigma, u \rangle^3 + \frac{1}{\sqrt{2 N}} \langle \mathbf{W}, \sigma^{\otimes 3} \rangle,
\qquad \sigma, u \in S^{N-1}(1),\ \lambda > 0
$$

(equivalently, in the Auffinger–Ben Arous–Černý normalization $H_{N, 3}(\tilde{\sigma}) + \tilde{\lambda} N (\langle \tilde{\sigma}, \tilde{u}\rangle / N)^3$ on $S^{N-1}(\sqrt{N})$, $\tilde{\lambda} = \sqrt{2}\,\lambda$).

**Theorem (Worked hypothesis-removal check, Part 1: informative-cap trivialization for $p = 3$).** Specializing Propositions 1 and 2 of Ben Arous–Mei–Montanari–Nica (2019, §2) to $p = 3$:

1. (Exact critical SNR and cap boundary.) The informative threshold and correlation boundary are

$$
\lambda_c(3) = \sqrt{\frac{1}{2 \cdot 3}\, \frac{2^2}{1^1}} = \sqrt{\frac{2}{3}} \approx 0.816497
\qquad \Bigl(\tilde{\lambda}_c(3) = \frac{2}{\sqrt{3}} \text{ in ABC normalization}\Bigr),
$$

$$
m_c(\lambda, 3) = \left(\frac{1}{2 \sqrt{3}\, \lambda}\right)^{\!1/3}.
$$

2. (Zero informative spurious complexity and unique aligned overlap.) For every $\lambda > 0$, on the entire informative cap $m \in [m_c(\lambda, 3), 1]$ the complexity $S_\star(m) = S_G(m)$ (and hence also the local-maximum complexity $S_0(m) \le S_G(m)$) satisfies $S_G(m) \le 0$. For $\lambda < \lambda_c(3)$, $S_G(m) < 0$ strictly everywhere on $[m_c, 1]$; for $\lambda > \lambda_c(3) = \sqrt{2/3}$,

$$
S_G(m) \le 0 \qquad \text{for all } m \in \bigl[m_c(\lambda, 3),\, 1\bigr],
$$

with $S_G(m) = 0$ if and only if $m = m_*(\lambda)$ is the unique solution in $[m_c(\lambda, 3), 1)$ of the exact quartic alignment equation

$$
m^2 (1 - m^2) = \frac{1}{6 \lambda^2}
\qquad \Longleftrightarrow \qquad
m_*(\lambda) = \sqrt{\frac{1 + \sqrt{1 - \frac{2}{3 \lambda^2}}}{2}} \in \left(\frac{1}{\sqrt{2}},\, 1\right).
$$

Notice that $\max_{m \in [0, 1]} m^2(1 - m^2) = \frac{1}{4}$ is attained at $m = 1/\sqrt{2}$, matching $\frac{1}{6 \lambda_c(3)^2} = \frac{1}{4}$ identically! Thus, for $\lambda > \lambda_c(3)$, every correlation $m \in [m_c, 1] \setminus \{m_*(\lambda)\}$ has strictly negative complexity $S_G(m) < 0$, so exponentially many spurious critical points and spurious local maxima in the informative cap vanish completely, leaving zero exponential complexity concentrated at the unique informative overlap $m_*(\lambda) \to 1$ as $\lambda \to \infty$.

## Depends on

- [Spiked Gaussian tensor model and maximum-likelihood landscape](../kac-rice-and-random-landscapes/spiked-tensor-model-and-mle-landscape.md): spiked $p$-tensor landscape $f(\sigma)$ at $p = 3$
- [Ben Arous–Mei–Montanari–Nica spiked tensor landscape complexity and SNR threshold](../kac-rice-and-random-landscapes/ben-arous-mei-montanari-nica-spiked-tensor-complexity.md): general spiked-tensor complexity $S_\star(m, x), S_0(m, x)$ and threshold $\lambda_c(p)$
- [Worked total complexity Sigma_3 = (1/2) log 2 for the spherical 3-spin model](p3-spherical-total-complexity-log2-over-2.md): unspiked $p = 3$ complexity baseline $\Sigma_3 = \frac{1}{2}\log 2$

## Proof depends on

- [Ben Arous–Mei–Montanari–Nica spiked tensor landscape complexity and SNR threshold](../kac-rice-and-random-landscapes/ben-arous-mei-montanari-nica-spiked-tensor-complexity.md): specialization of $S_G(m) \le 0$ and $m^{2p-4}(1 - m^2) = (2p\lambda^2)^{-1}$ to $p = 3$

## Sources

- G. Ben Arous, S. Mei, A. Montanari, and M. Nica, "The Landscape of the Spiked Tensor Model", *Communications on Pure and Applied Mathematics* 72 (2019), 2282–2330, §2 (Propositions 1 and 2 evaluated at $p = 3$), [doi:10.1002/cpa.21861](https://doi.org/10.1002/cpa.21861).
