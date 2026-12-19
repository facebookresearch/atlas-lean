# Bit-flipping decoding and decoding failure rate bounds for QC-MDPC codes

For a QC-MDPC code of block length $r$, row weight $w = 2d$, and error weight $t$, one-round and Black-Gray-Flip (BGF) bit-flipping decoders achieve decoding failure rates decaying exponentially in $r$ when $t \cdot d / r$ lies below the bit-flipping threshold.

Let $H = (H_0 \mid H_1) \in \mathbb{F}_2^{r \times 2r}$ be a QC-MDPC parity-check matrix of column weight $d$ (row weight $w = 2d$) and let $e = (e_0, e_1) \in \mathbb{F}_2^{2r}$ be a uniform error vector of weight $t$ with syndrome $s = H e^\top$. For each bit position $j \in \{0, \dots, 2r - 1\}$, the **unsatisfied parity-check counter** is

$$
\mathrm{upc}_j(s) = \#\{i \in \{0, \dots, r - 1\} : H_{i, j} = 1 \text{ and } s_i = 1\} \in \{0, \dots, d\}.
$$

At each iteration, a threshold bit-flipping decoder flips every coordinate $j$ with $\mathrm{upc}_j(s) \ge T$ (with Black-Gray-Flip additionally re-evaluating masked positions whose counters lie near the threshold $T$).

1. **Counter-distribution separation (Sendrier–Vasseur):** Conditioned on the syndrome weight $|s|$, the unsatisfied parity-check counters $\mathrm{upc}_j(s)$ follow hypergeometric/binomial-like distributions whose means $\mu_1$ (for erroneous bits $e_j = 1$) and $\mu_0$ (for error-free bits $e_j = 0$) separate sharply whenever $d$ and $t$ satisfy the asymptotic scaling $t d = o(r)$ (specifically $t \le c \sqrt{r / \log r}$ for $d = \Theta(\sqrt{r \log r})$).
2. **Provable one-step and multi-round DFR decay:** Under the independent-counter approximation (and rigorously for one-round / bounded-step decoding of random MDPC matrices via concentration inequalities on the bipartite Tanner graph), choosing threshold $T \approx (d + 1)/2$ drives the decoding failure rate to $\mathrm{DFR}(r, d, t) \le \exp(-\Omega(d))$—and for BIKE parameters, extrapolates below $2^{-128}$ to satisfy the Fujisaki–Okamoto IND-CCA requirement.

## Depends on

- [Moderate-density parity-check (MDPC) and QC-MDPC codes](mdpc-and-qc-mdpc-codes.md)
- [QC-MDPC McEliece and BIKE key encapsulation mechanism](qc-mdpc-mceliece-and-bike-kem.md)

## Proof depends on

- [Moderate-density parity-check (MDPC) and QC-MDPC codes](mdpc-and-qc-mdpc-codes.md)

## Expansion

Break down into: (1) exact parity-check equation probability $\Pr[s_i = 1 \mid H_{i,j} = 1, e_j = b]$ ($b \in \{0, 1\}$) via Krawtchouk polynomials / odd-weight binomial sums; (2) concentration bound on $\mathrm{upc}_j$ for a fixed threshold $T$; (3) union bound over all $2r$ bit positions showing single-step or two-step error-weight contraction with failure probability $\exp(-\Omega(d))$.

## Sources

- J.-P. Tillich, "The decoding failure probability of MDPC codes", in *IEEE ISIT 2018*, pp. 941–945, [doi:10.1109/ISIT.2018.8437843](https://doi.org/10.1109/ISIT.2018.8437843), Theorem 1.
- N. Sendrier and V. Vasseur, "On the decoding failure rate of QC-MDPC bit-flipping decoders", in *PQCrypto 2019*, Lecture Notes in Computer Science 11505, Springer, 2019, pp. 404–416, [doi:10.1007/978-3-030-25510-7_22](https://doi.org/10.1007/978-3-030-25510-7_22).
- N. Drucker, S. Gueron, and D. Kostic, "QC-MDPC decoders with several shades of gray", in *PQCrypto 2020*, LNCS 12100, Springer, 2020, pp. 35–50, [doi:10.1007/978-3-030-44223-1_3](https://doi.org/10.1007/978-3-030-44223-1_3).
