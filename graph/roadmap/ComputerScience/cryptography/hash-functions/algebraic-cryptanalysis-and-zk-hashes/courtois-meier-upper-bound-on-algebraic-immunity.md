# Courtois–Meier upper bound on algebraic immunity

Every $n$-variable Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$ ($n \ge 1$) has algebraic immunity at most $\lceil n / 2 \rceil$, and this bound is tight.

Let $n \ge 1$ and let $f : \mathbb{F}_2^n \to \mathbb{F}_2$ be any Boolean function.

**Theorem (Courtois–Meier, 2003; Meier–Pasalic–Carlet, 2004).**

1. **Universal upper bound:** Every $f \in \mathcal{B}_n$ satisfies

$$
\mathrm{AI}(f) \le \left\lceil \frac{n}{2} \right\rceil.
$$

2. **Tightness:** For every $n \ge 1$, there exist balanced Boolean functions on $\mathbb{F}_2^n$ achieving the maximum algebraic immunity $\mathrm{AI}(f) = \lceil n / 2 \rceil$: the construction of Carlet and Feng (2008) over $\mathbb{F}_{2^n}$ yields balanced optimal-AI functions for every $n \ge 2$, and for odd $n$ the majority function $f(x) = \mathbf{1}_{\mathrm{wt}(x) \ge \lceil n/2 \rceil}$ is also balanced with $\mathrm{AI}(f) = (n + 1)/2$ (for even $n$, majority still achieves $\mathrm{AI}(f) = n/2$ with weight $2^{n-1} + \tfrac{1}{2}\binom{n}{n/2}$). The iterative construction of Dalai, Gupta and Maitra (2005), which adds two variables at each step, reaches $\mathrm{AI}(f) = \lceil n / 2 \rceil$ for every $n$ when started from a nonconstant function of one or two variables.

## Proof sketch

Set $d = \lceil n / 2 \rceil$ and let $V_d = \{g \in \mathcal{B}_n : \deg(g) \le d\}$ be the $\mathbb{F}_2$-vector space of Boolean polynomials of degree at most $d$, which has dimension $N_d = \sum_{i=0}^d \binom{n}{i}$. Because $\binom{n}{i} = \binom{n}{n - i}$, we have $2 N_d \ge \sum_{i=0}^n \binom{n}{i} + \binom{n}{d} > 2^n$ (strictly greater since $\binom{n}{d} \ge 1$), so $N_d > 2^{n - 1}$. Let $S_1 = \{x \in \mathbb{F}_2^n : f(x) = 1\}$ and $S_0 = \mathbb{F}_2^n \setminus S_1$; since $|S_1| + |S_0| = 2^n$, at least one of $|S_1|, |S_0|$ is at most $2^{n - 1}$. Assume $|S_1| \le 2^{n - 1}$ (otherwise replace $f$ by $1 \oplus f$). Evaluation of $g \in V_d$ on $S_1$ is an $\mathbb{F}_2$-linear map $V_d \to \mathbb{F}_2^{|S_1|}$ from a space of dimension $N_d > 2^{n-1} \ge |S_1|$; by the rank-nullity theorem, its kernel contains a nonzero $g \in V_d$, which satisfies $f \cdot g = 0$ and $\deg(g) \le \lceil n/2 \rceil$.

## Depends on

- [Algebraic immunity of a Boolean function](algebraic-immunity-of-boolean-functions.md)
- [Dimension and distance of binary Reed–Muller codes](../../../../InformationTheory/error-correcting-codes/reed-muller-codes-dimension-and-distance.md)
- [Cardinal ranks of the image and kernel](../../../../LinearAlgebra/bases-and-dimension/rank-nullity-theorem/cardinal-ranks-of-the-image-and-kernel.md)

## Proof depends on

- [Algebraic immunity of a Boolean function](algebraic-immunity-of-boolean-functions.md)
- [Dimension and distance of binary Reed–Muller codes](../../../../InformationTheory/error-correcting-codes/reed-muller-codes-dimension-and-distance.md)
- [Cardinal ranks of the image and kernel](../../../../LinearAlgebra/bases-and-dimension/rank-nullity-theorem/cardinal-ranks-of-the-image-and-kernel.md)

## Sources

- N. T. Courtois and W. Meier, "Algebraic Attacks on Stream Ciphers with Linear Feedback", *EUROCRYPT 2003*, LNCS 2656, Springer, 2003, Theorem 6.0.1 ([DOI 10.1007/3-540-39200-9_21](https://doi.org/10.1007/3-540-39200-9_21)).
- W. Meier, E. Pasalic, and C. Carlet, "Algebraic Attacks and Decomposition of Boolean Functions", *EUROCRYPT 2004*, LNCS 3027, Springer, 2004, Section 3 ([DOI 10.1007/978-3-540-24676-3_28](https://doi.org/10.1007/978-3-540-24676-3_28)).
- D. K. Dalai, K. C. Gupta, and S. Maitra, "Cryptographically Significant Boolean Functions: Construction and Analysis in Terms of Algebraic Immunity", *FSE 2005*, LNCS 3557, Springer, 2005, Section 3, Construction 1 and Theorem 1 ([DOI 10.1007/11502760_7](https://doi.org/10.1007/11502760_7)).
- C. Carlet and K. Feng, "An Infinite Class of Balanced Functions with Optimal Algebraic Immunity, Good Immunity to Fast Algebraic Attacks and Good Nonlinearity", *ASIACRYPT 2008*, LNCS 5350, Springer, 2008, Theorem 1 ([DOI 10.1007/978-3-540-89255-7_26](https://doi.org/10.1007/978-3-540-89255-7_26)).
