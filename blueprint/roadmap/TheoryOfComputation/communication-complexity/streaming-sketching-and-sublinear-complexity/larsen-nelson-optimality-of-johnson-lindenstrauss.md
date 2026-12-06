# Larsen–Nelson optimality of the Johnson–Lindenstrauss lemma

The Johnson–Lindenstrauss target dimension $k = O(\varepsilon^{-2} \log N)$ is optimal up to constant factors even for arbitrary nonlinear embeddings: there exists an $N$-point set in $\mathbb{R}^N$ requiring $k = \Omega(\varepsilon^{-2} \log N)$.

## Statement

There exist absolute constants $c_0 \in (0, 1/2)$ and $c_1 > 0$ such that for every integer $N \ge 2$ and every distortion parameter $\varepsilon$ satisfying $N^{-0.49} < \varepsilon < c_0$, there exists a set $X \subseteq \mathbb{R}^N$ of size $|X| = N$ such that every map $f : X \to \mathbb{R}^k$ satisfying

$$
(1 - \varepsilon)\|x - y\|_2 \le \|f(x) - f(y)\|_2 \le (1 + \varepsilon)\|x - y\|_2
$$

for all $x, y \in X$ must have target dimension

$$
k \ge c_1 \varepsilon^{-2} \log N.
$$

Unlike Alon's earlier $\Omega(\varepsilon^{-2} \log N / \log(1/\varepsilon))$ bound on the simplex, Larsen–Nelson's construction augments standard basis vectors with scaled sparse subset vectors and removes the logarithmic gap completely.

## Expansion

Factor the Larsen–Nelson encoding proof into four components:

1. *Hard point set*: take the origin $0$, the standard basis $e_1, \dots, e_d \in \mathbb{R}^d$, and a family of $N - d - 1$ scaled $s$-sparse vectors $y_S = s^{-1/2} \sum_{i \in S} e_i$ for subsets $S \subseteq \{1, \dots, d\}$ of size $s = \Theta(\varepsilon^{-2})$.
2. *Volume / packing net in $\mathbb{R}^k$*: quantize the embedded basis vectors $f(e_i)$ and subset vectors $f(y_S)$ onto an $\varepsilon$-net of the Euclidean ball in $\mathbb{R}^k$.
3. *Encoding argument*: show that every sparse vector $y_S$ has large inner product with its support elements $e_i$ ($i \in S$) and zero inner product outside $S$, enabling recovery of a large constant fraction of $S$ from the quantized images if $k = o(\varepsilon^{-2} \log N)$.
4. *Counting contradiction*: compare the $\log \binom{d}{s}$ information bits required to specify all subsets $S$ against the total bits available in the quantized embedding in $\mathbb{R}^k$.

## Depends on

- [Johnson–Lindenstrauss lemma](../../../Geometry/metric-geometry/johnson-lindenstrauss.md)

## Proof depends on

- [Johnson–Lindenstrauss lemma](../../../Geometry/metric-geometry/johnson-lindenstrauss.md)

## Background

- [Oblivious Johnson–Lindenstrauss distributions and $\ell_2$-subspace embeddings](subspace-embedding-and-oblivious-jl.md): Oblivious JL distributions and subspace embeddings.

## Sources

- K. G. Larsen and J. Nelson, "Optimality of the Johnson–Lindenstrauss lemma", *Proceedings of the 58th Annual IEEE Symposium on Foundations of Computer Science (FOCS)*, pp. 633–638, 2017, Theorem 2, [https://doi.org/10.1109/FOCS.2017.64](https://doi.org/10.1109/FOCS.2017.64).
