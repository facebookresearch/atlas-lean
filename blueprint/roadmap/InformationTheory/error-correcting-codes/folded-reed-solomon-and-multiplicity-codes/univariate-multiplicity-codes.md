# Univariate multiplicity codes

Let $p$ be a prime, $\alpha_1, \dots, \alpha_n \in \mathbb{F}_p$ and $k, s \in \mathbb{N}$. The *univariate multiplicity code* encoder of order $s$ is the $\mathbb{F}_p$-linear map sending each $f \in \mathbb{F}_p[x]$ with $\deg f < k$ to

$$
\Big( \big(f(\alpha_i), f'(\alpha_i), \dots, f^{(s-1)}(\alpha_i)\big) \Big)_{i=1}^{n} \in (\mathbb{F}_p^{s})^{n},
$$

where $f^{(j)}$ is the $j$-fold ordinary derivative and $f^{(0)} = f$; the code is its range. A zero length or order gives empty words or blocks.

## Remarks

Kopparty, Saraf and Yekhanin, and Kopparty (Definition 2.4, with Hasse derivatives on the whole field), take a prime $p \ge k$ and distinct points $\alpha_1, \dots, \alpha_n$, with $k \le sn$; no distinctness or size condition is needed to define the encoder. The code has [rate](rate-encode.md) $R = k/(sn)$, and its relative distance is at least $1 - R$, since a nonzero polynomial of degree $< k$ has at most $(k-1)/s$ [roots of multiplicity](../list-decoding/has-root-mult.md) at least $s$. For $s = 1$ it is the [Reed–Solomon code](../reed-solomon-codes/code.md).

## Sources

- Swastik Kopparty, Shubhangi Saraf, Sergey Yekhanin, "High-rate codes with sublinear-time decoding", Journal of the ACM 61(5) (2014).
- Swastik Kopparty, "List-decoding multiplicity codes", Theory of Computing 11 (2015).
