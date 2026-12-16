# Multi-index weighted Taylor algebra and polydisk bounds

Power-series coefficient sequences indexed by $\mathbb{N}^d$ with a geometric multi-weight form a Banach algebra under the Cauchy product, the weighted norm bounds the corresponding power series on a closed polydisk, and in the validated parametrization setting of the source it yields an error bound on the real parameter domain and a bound on the coefficients outside the truncation.

Let $d \ge 1$, let $\mathbb{N} = \{0, 1, 2, \dots\}$, and let $\nu = (\nu_1, \dots, \nu_d)$ with every $\nu_i > 0$. For multi-indices $k = (k_1, \dots, k_d) \in \mathbb{N}^d$ write $|k| = k_1 + \dots + k_d$, $\theta^k = \theta_1^{k_1} \cdots \theta_d^{k_d}$ for $\theta \in \mathbb{C}^d$, $\nu^k = \nu_1^{k_1} \cdots \nu_d^{k_d}$, and $\hat{k} \preceq k$ when $\hat{k}_i \le k_i$ for every $i$.

**1. The space (van den Berg–Mireles James–Reinhardt 2016, Section 3.1, Eq. (35)).** The space $W^\nu$ consists of all complex sequences $w = (w_k)_{k \in \mathbb{N}^d}$ with

$$
\|w\|_\nu := \sum_{k \in \mathbb{N}^d} |w_k| \, \nu^{k} < \infty ,
$$

and is a Banach space under this norm.

**2. Cauchy product (same source, Section 3.1, Eq. (36)).** For $w, \tilde{w} \in W^\nu$ define

$$
(w * \tilde{w})_k := \sum_{\hat{k} \in \mathbb{N}^d,\ \hat{k} \preceq k} w_{k - \hat{k}} \, \tilde{w}_{\hat{k}} \qquad (k \in \mathbb{N}^d).
$$

Then $(W^\nu, *)$ is a Banach algebra: $w * \tilde{w} \in W^\nu$ and $\|w * \tilde{w}\|_\nu \le \|w\|_\nu \|\tilde{w}\|_\nu$. For $d = 1$ this is the one-sided Taylor space with weight $\nu_1$ and $(w * \tilde{w})_k = \sum_{j=0}^{k} w_{k-j} \tilde{w}_j$.

**3. Power series on the polydisk (same source, Section 2, Eqs. (6)–(7), and Section 3.1).** Let $\mathbb{B}_\nu := \{ z \in \mathbb{C}^d : |z_i| \le \nu_i \text{ for } 1 \le i \le d \}$ be the closed polydisk. For $w \in W^\nu$ the power series $P_w(\theta) := \sum_{k \in \mathbb{N}^d} w_k \theta^k$ is well defined on $\mathbb{B}_\nu$: since $|\theta^k| \le \nu^k$ there, it converges absolutely at every $\theta \in \mathbb{B}_\nu$, with

$$
|P_w(\theta)| \le \sum_{k \in \mathbb{N}^d} |w_k| \, |\theta^k| \le \|w\|_\nu \qquad (\theta \in \mathbb{B}_\nu).
$$

**4. Error bound on the symmetric parameter domain (same source, Section 2, Eqs. (10)–(13), and Section 4, Remark 4.2, Eq. (57)).** In the source's setting, fix integers $n \ge 1$ and $s$ with $0 \le 2s \le d$, and a radius $r \ge 0$. The parameter space carries the involution $\theta^* := \sigma_s \overline{\theta}$, where $\sigma_s$ swaps the two coordinates within each of the first $s$ pairs $(\theta_1, \theta_2), \dots, (\theta_{2s-1}, \theta_{2s})$ (indexing complex-conjugate eigenvalues) and fixes the remaining $d - 2s$ coordinates. Assume the weight is compatible with the involution, $\nu^* = \nu$ (that is, $\nu_{2i-1} = \nu_{2i}$ for $1 \le i \le s$), and let $\mathbb{B}^{\mathrm{sym}}_\nu := \{ \theta \in \mathbb{B}_\nu : \theta^* = \theta \}$ be the real parameter domain. Let $\hat{a}$ be a coefficient sequence supported in a finite truncation index set $\mathcal{I}_m$, let $\tilde{a}$ be the validated exact coefficient sequence with $\|\tilde{a}^j - \hat{a}^j\|_\nu \le r$ for every component $j = 1, \dots, n$, and let $P_m$ and $P$ be the corresponding truncated and exact parametrizations. Then for every $\theta \in \mathbb{B}^{\mathrm{sym}}_\nu$ and every $j$,

$$
|P^j(\theta) - P^j_m(\theta)| \le \sum_{k \in \mathbb{N}^d} |\tilde{a}^j_k - \hat{a}^j_k| \, |\theta^k| \le \|\tilde{a}^j - \hat{a}^j\|_\nu \le r .
$$

**5. Tail bound outside the truncation (same source, Remark 4.2, Eq. (58)).** In the same setting, $|\tilde{a}^j_k| \le r \, \nu^{-k}$ for every $k \notin \mathcal{I}_m$ and every $j$. This bounds the coefficients outside the truncation index set; it is a decay statement only in the coordinate directions with $\nu_i > 1$, since $\nu_i^{-k_i}$ does not decrease when $\nu_i \le 1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. B. van den Berg, J. D. Mireles James, and C. Reinhardt, *Computing (un)stable manifolds with validated error bounds: non-resonant and resonant spectra*, J. Nonlinear Sci. 26 (2016), 1055–1095, Section 2, Eqs. (6)–(7) and (10)–(13), Section 3.1, Eqs. (35)–(36), and Section 4, Remark 4.2, Eqs. (57)–(58) (equation numbers of the published version; the author manuscript numbers the Section 3.1 and Remark 4.2 displays (34)–(35) and (55)–(56)), [DOI:10.1007/s00332-016-9298-5](https://doi.org/10.1007/s00332-016-9298-5).
