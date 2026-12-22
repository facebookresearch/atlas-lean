# Hamming-weight and balancedness bounds from algebraic immunity

Any $n$-variable Boolean function $f$ with algebraic immunity $d = \mathrm{AI}(f) \ge 1$ has Hamming weight constrained by $\sum_{i=0}^{d-1} \binom{n}{i} \le \mathrm{wt}(f) \le \sum_{i=0}^{n-d} \binom{n}{i}$ and nonlinearity at least $2 \sum_{i=0}^{d-2} \binom{n-1}{i}$.

Let $n \ge 1$ and $f : \mathbb{F}_2^n \to \mathbb{F}_2$ be a Boolean function with Hamming weight $\mathrm{wt}(f) = |\{x \in \mathbb{F}_2^n : f(x) = 1\}|$, nonlinearity $\mathrm{nl}(f) = \min_{\deg(a) \le 1} \mathrm{wt}(f \oplus a)$, and algebraic immunity $d = \mathrm{AI}(f) \ge 1$.

**Theorem.**

1. **Weight sandwich bound:** The Hamming weight of $f$ satisfies

$$
\sum_{i=0}^{d - 1} \binom{n}{i} \le \mathrm{wt}(f) \le \sum_{i=0}^{n - d} \binom{n}{i} = 2^n - \sum_{i=0}^{d - 1} \binom{n}{i}.
$$

2. **Forced balancedness for odd $n$:** When $n = 2k + 1$ is odd and $f$ attains the Courtois–Meier ceiling $d = \lceil n / 2 \rceil = k + 1$, both the lower and upper bounds equal $\sum_{i=0}^k \binom{2k + 1}{i} = 2^{2k} = 2^{n - 1}$, so every optimal-AI Boolean function in an odd number of variables is necessarily balanced ($\mathrm{wt}(f) = 2^{n-1}$).
3. **Lobanov's tight nonlinearity lower bound (Lobanov, 2006):** For every $f \in \mathcal{B}_n$ with algebraic immunity $d \ge 2$, the nonlinearity satisfies

$$
\mathrm{nl}(f) \ge 2 \sum_{i=0}^{d - 2} \binom{n - 1}{i}.
$$

## Proof sketch

For (1), suppose for contradiction that $\mathrm{wt}(f) < \sum_{i=0}^{d-1} \binom{n}{i}$. Then the evaluation linear map from $V_{d-1} = \{g \in \mathcal{B}_n : \deg(g) \le d - 1\}$ (dimension $\sum_{i=0}^{d-1} \binom{n}{i}$) to $\mathbb{F}_2^{\mathrm{wt}(f)}$ on $\operatorname{supp}(f)$ has nontrivial kernel by rank-nullity, producing a nonzero $g \in V_{d-1}$ with $f \cdot g = 0$, contradicting $\mathrm{AI}(f) = d$. Applying the same argument to $1 \oplus f$ gives the upper bound. For (2), binomial symmetry at $n = 2k + 1, d = k + 1$ forces $\mathrm{wt}(f) = 2^{n-1}$. For (3), let $a \in \mathcal{B}_n$ be an affine function minimizing $\mathrm{wt}(f \oplus a) = \mathrm{nl}(f)$. By an invertible affine coordinate change, assume $a(x) = x_1$ (the constant $a$ case already gives $\mathrm{wt} \ge \sum_{i=0}^{d-1} \binom{n}{i} \ge 2 \sum_{i=0}^{d-2} \binom{n-1}{i}$). Partitioning $\mathbb{F}_2^n$ into hyperplanes $x_1 = 0$ and $x_1 = 1$, if $S_0 = \{x : x_1 = 0, f(x) = 1\}$ has size $< \sum_{i=0}^{d-2} \binom{n-1}{i}$ then there is a nonzero $h(x_2, \dots, x_n)$ of degree $\le d - 2$ vanishing on $S_0$, whence $(1 \oplus x_1) h$ has degree $\le d - 1$ and annihilates $f$, contradiction; symmetrically $|\{x : x_1 = 1, f(x) = 0\}| \ge \sum_{i=0}^{d-2} \binom{n-1}{i}$ (otherwise $x_1 h'$ annihilates $1 \oplus f$). Summing the two disjoint disagreement counts yields $\mathrm{wt}(f \oplus x_1) \ge 2 \sum_{i=0}^{d-2} \binom{n-1}{i}$.

## Depends on

- [Algebraic immunity of a Boolean function](algebraic-immunity-of-boolean-functions.md)
- [Courtois–Meier upper bound on algebraic immunity](courtois-meier-upper-bound-on-algebraic-immunity.md)
- [Cardinal ranks of the image and kernel](../../../../LinearAlgebra/bases-and-dimension/rank-nullity-theorem/cardinal-ranks-of-the-image-and-kernel.md)

## Proof depends on

- [Algebraic immunity of a Boolean function](algebraic-immunity-of-boolean-functions.md)
- [Courtois–Meier upper bound on algebraic immunity](courtois-meier-upper-bound-on-algebraic-immunity.md)
- [Dimension and distance of binary Reed–Muller codes](../../../../InformationTheory/error-correcting-codes/reed-muller-codes-dimension-and-distance.md)
- [Cardinal ranks of the image and kernel](../../../../LinearAlgebra/bases-and-dimension/rank-nullity-theorem/cardinal-ranks-of-the-image-and-kernel.md)

## Sources

- C. Carlet and K. Feng, "An Infinite Class of Balanced Functions with Optimal Algebraic Immunity, Good Immunity to Fast Algebraic Attacks and Good Nonlinearity", *ASIACRYPT 2008*, LNCS 5350, Springer, 2008, Section 2, p. 430 ([DOI 10.1007/978-3-540-89255-7_26](https://doi.org/10.1007/978-3-540-89255-7_26)).
- M. S. Lobanov, "Exact relation between nonlinearity and algebraic immunity", *Discrete Mathematics and Applications* 16(5), 2006, pp. 453–460 ([DOI 10.1515/156939206779238418](https://doi.org/10.1515/156939206779238418)).
- C. Carlet, *Boolean Functions for Cryptography and Coding Theory*, Cambridge University Press, 2021, Section 3.1.5 ([DOI 10.1017/9781108606806](https://doi.org/10.1017/9781108606806)).
