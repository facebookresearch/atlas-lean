# Binomial law of the rare-allele detection count

Let $\varphi, c \in [0, 1]$, and let
$A_{ij}$ (chromosome $j$ of sample $i$ carries the allele) and $C_{ij}$ (it is covered at the
variant), for $i < \sigma$ and $j \in \{0, 1\}$, be measurable events, mutually independent
under a measure $P$, with $P(A_{ij}) = \varphi$ and $P(C_{ij}) = c$. Let
$D_i = (A_{i0} \cap C_{i0}) \cup (A_{i1} \cap C_{i1})$, $q = 2\varphi c - \varphi^2 c^2$ and
$K = \sum_{i < \sigma} \mathbf{1}_{D_i}$. Then $P(D_i) = q$ for every $i$, $q \in [0, 1]$, $K$
has law $\operatorname{Bin}(\sigma, q)$ under $P$, and for every $N \in \mathbb{N}$,
$P(K \ge N) = \sum_{k=N}^{\sigma} \binom{\sigma}{k} q^k (1 - q)^{\sigma - k}$. Derived here from
the rare-allele part of `binomial_discovery_probability`, which gives the law as a mass function.

## Sources

- M. C. Wendl and R. K. Wilson, BMC Genomics 10 (2009), 485, Theorem 1 (Eqs. 1 and 3) and its proof; the bound $q \in [0, 1]$ is derived here.
