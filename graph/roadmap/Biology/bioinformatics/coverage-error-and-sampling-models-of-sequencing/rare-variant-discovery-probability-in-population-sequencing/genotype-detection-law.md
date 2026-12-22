# Binomial law of the rare-genotype detection count

Let $\varphi, c \in [0, 1]$, and let
$G_i$ (sample $i$ has the genotype) and $C_{ij}$ (its chromosome $j$ is covered at the
variant), for $i < \sigma$ and $j \in \{0, 1\}$, be measurable events, mutually independent
under a measure $P$, with $P(G_i) = \varphi$ and $P(C_{ij}) = c$. Let
$D_i = G_i \cap C_{i0} \cap C_{i1}$, $q = \varphi c^2$ and
$K = \sum_{i < \sigma} \mathbf{1}_{D_i}$. Then $P(D_i) = q$ for every $i$, $q \in [0, 1]$, $K$
has law $\operatorname{Bin}(\sigma, q)$ under $P$, and for every $N \in \mathbb{N}$,
$P(K \ge N) = \sum_{k=N}^{\sigma} \binom{\sigma}{k} q^k (1 - q)^{\sigma - k}$. Derived here from
the rare-genotype part of `binomial_discovery_probability`, which gives the law as a mass function.

## Sources

- M. C. Wendl and R. K. Wilson, BMC Genomics 10 (2009), 485, Theorem 2 (Eq. 4, with Eq. 3) and its proof; the bound $q \in [0, 1]$ is derived here.
