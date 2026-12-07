# Exponential superposition capacity of almost-orthogonal frames

For any coherence tolerance $\varepsilon \in (0, 1)$, a $d$-dimensional Euclidean space admits $m \ge \exp(c \varepsilon^2 d)$ unit vectors with all pairwise inner products bounded in magnitude by $\varepsilon$.

Let $d \ge 1$ and $\varepsilon \in (0, 1)$.

There exists a universal constant $c > 0$ (for example, $c = \frac{1}{8}$ from sub-Gaussian / Johnson–Lindenstrauss concentration on $\mathbb{S}^{d-1}$) such that for every integer $m \ge 2$ satisfying

$$
m \le \exp(c \varepsilon^2 d),
$$

there exists a unit-norm frame $D = [d_1, \dots, d_m] \in \mathbb{R}^{d \times m}$ with mutual coherence $\mu(D) = \max_{1 \le i < j \le m} |\langle d_i, d_j \rangle| \le \varepsilon$.

Equivalently, $\mathbb{R}^d$ can store exponentially many features $m = \exp(\Omega(\varepsilon^2 d))$ in superposition with pairwise interference at most $\varepsilon$, in contrast to the linear limit $m \le d$ for exact orthogonality ($\varepsilon = 0$).

**Proof outline.** Apply the Johnson–Lindenstrauss lemma (with distortion parameter $\varepsilon' = \varepsilon / 3$ (so normalized images satisfy $|\langle \tilde{e}_i, \tilde{e}_j \rangle| \le 2\varepsilon' / (1 - \varepsilon') \le \varepsilon$ for all $\varepsilon \in (0, 1)$)) to the $m$ standard basis vectors $e_1, \dots, e_m \in \mathbb{R}^m$ and the origin $0$, mapping them into $\mathbb{R}^d$ whenever $d \ge C_0 \varepsilon^{-2} \log m$, and normalize the resulting images; alternatively, draw $d_1, \dots, d_m$ independently and uniformly on $\mathbb{S}^{d-1}$ and apply spherical cap / sub-Gaussian concentration together with a union bound over all $\binom{m}{2}$ pairs.

## Depends on

- [Mutual coherence of a unit-norm dictionary or frame](mutual-coherence-of-a-unit-norm-frame.md)
- [Johnson–Lindenstrauss lemma](../../../../Geometry/metric-geometry/johnson-lindenstrauss.md)

## Proof depends on

- [Mutual coherence of a unit-norm dictionary or frame](mutual-coherence-of-a-unit-norm-frame.md)
- [Johnson–Lindenstrauss lemma](../../../../Geometry/metric-geometry/johnson-lindenstrauss.md)
- [Distributional Johnson–Lindenstrauss lemma](../../../randomized-algorithms/probabilistic-analysis-tools/distributional-johnsonlindenstrauss-lemma.md)

## Sources

- S. Dasgupta and A. Gupta, *An elementary proof of a theorem of Johnson and Lindenstrauss*, Random Structures & Algorithms 22(1) (2003), 60–65, Theorem 2.1. <https://doi.org/10.1002/rsa.10073>
- R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data Science*, Cambridge University Press, 2018, Section 5.3 (Johnson–Lindenstrauss lemma and almost-orthogonal vectors). <https://doi.org/10.1017/9781108231596>
