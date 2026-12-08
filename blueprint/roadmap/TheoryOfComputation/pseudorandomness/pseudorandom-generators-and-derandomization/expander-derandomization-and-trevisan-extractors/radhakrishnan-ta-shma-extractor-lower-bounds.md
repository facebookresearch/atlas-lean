# Radhakrishnan–Ta-Shma seed-length and entropy-loss lower bounds for extractors

Every nontrivial $(k, \varepsilon)$-extractor with $k \le n - \log_2 C$ and $m \ge d + 1$ (resp. $m \ge d + 2$) requires seed length $d \ge \log_2(n - k) + 2\log_2(1/\varepsilon) - O(1)$ and entropy loss $k + d - m \ge 2\log_2(1/\varepsilon) - O(1)$.

## Statement

There exists an absolute constant $C > 0$ such that for all integers $n, d, m \ge 1$, $k \in [1, n - \log_2 C]$ (i.e. $2^k \le 2^n / C$), and error $\varepsilon \in (0, 1/2)$, if $\mathrm{Ext} : \{0,1\}^n \times \{0,1\}^d \to \{0,1\}^m$ is a $(k, \varepsilon)$-extractor, then:

1. *Seed-length lower bound*: if $m \ge d + 1$ (equivalently $2^d \le 2^m / 2$, so the extractor outputs at least one bit beyond the seed), then

$$
d \ge \log_2(n - k) + 2 \log_2(1 / \varepsilon) - O(1).
$$

2. *Entropy-loss lower bound*: if $m \ge d + 2$ (equivalently $2^d \le 2^m / 4$), then

$$
k + d - m \ge 2 \log_2(1 / \varepsilon) - O(1)
$$

## Proof

Interpret $\mathrm{Ext}$ as a bipartite multigraph between $N = 2^n$ source vertices (left) and $M = 2^m$ output vertices (right) of left degree $D = 2^d$. To prove the seed-length bound under $D \le M / 2$, pick a random balanced test set $T \subseteq \{0,1\}^m$ of size $M/2$ and count left vertices $x$ whose neighborhood bias $|\Gamma(x) \cap T| / D - 1/2$ exceeds $\varepsilon$: by binomial anti-concentration at scale $1/\sqrt{D}$, if $D < c \varepsilon^{-2} (n - k)$ then there exists $T$ for which at least $2^k$ left vertices exceed bias $\varepsilon$; applying the definition of a $(k, \varepsilon)$-extractor to the flat distribution on those $2^k$ vertices gives a contradiction. The entropy-loss bound under $D \le M/4$ follows analogously by bounding second moments of neighbor counts in $T$ against $2^k D / M$.

## Depends on

- [Guessing probability, min-entropy and collision probability](../../../../ComputerScience/cryptography/hash-functions-and-random-oracles/randomness-extraction/guessing-probability-min-entropy-and-collision.md)

## Proof depends on

- [Guessing probability, min-entropy and collision probability](../../../../ComputerScience/cryptography/hash-functions-and-random-oracles/randomness-extraction/guessing-probability-min-entropy-and-collision.md)

## Sources

- J. Radhakrishnan and A. Ta-Shma, "Bounds for dispersers, extractors, and depth-two superconcentrators", *SIAM Journal on Discrete Mathematics* 13(1):2–24, 2000, Theorem 1.9, [https://doi.org/10.1137/S0895480197329508](https://doi.org/10.1137/S0895480197329508).
