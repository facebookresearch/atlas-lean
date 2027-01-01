# Heavy-tailed risk minimization via median-of-means tournaments

Under $L_4$–$L_2$ norm equivalence on both $\mathcal{F} - \mathcal{F}$ and $\mathcal{F} - Y$ together with a known upper bound $\sigma \ge \|f^* - Y\|_{L^2}$, the Lugosi–Mendelson median-of-means tournament estimator achieves accuracy $c r$ with probability at least $1 - \exp(-c_0 N \min\{1, \sigma^{-2} r^2\})$ for every $r \ge 2 r^*(f^*)$.

Let $N \ge 1$, let $(X_1, Y_1), \dots, (X_N, Y_N)$ be i.i.d. draws from $P$, and suppose Lugosi–Mendelson Assumption 2.1 holds for a locally compact convex class $\mathcal{F} \subset L^2(\mu)$ and $Y \in L^2$ with unique risk minimizer $f^* \in \mathcal{F}$ and constants $L \ge 1$ and $\sigma > 0$:

- $\|f - h\|_{L^4} \le L \|f - h\|_{L^2}$ for all $f, h \in \mathcal{F}$;
- $\|f - Y\|_{L^4} \le L \|f - Y\|_{L^2}$ for all $f \in \mathcal{F}$;
- $\|f^* - Y\|_{L^2} \le \sigma$ (with $L$ and $\sigma$ known).

Writing $\mathcal{F}_{h, r} = (\mathcal{F} - h) \cap r B_{L^2}$ and $D$ for the unit ball in $L^2(\mu)$, define the packing-number radii (Definitions 2.2 and 2.4, Equations (2.1)–(2.2))

$$
\lambda_Q(\kappa, \eta, h) = \inf\bigl\{r > 0 : \log \mathcal{M}(\mathcal{F}_{h, r}, \eta r D) \le \kappa^2 N\bigr\}, \qquad \lambda_M(\kappa, \eta, h) = \inf\bigl\{r > 0 : \log \mathcal{M}(\mathcal{F}_{h, r}, \eta r D) \le \kappa^2 N r^2\bigr\},
$$

together with the localized oscillation radii (Equations (2.5)–(2.6)) $r_E(\kappa, h) = \inf\bigl\{r > 0 : \mathbb{E}\sup_{u \in \mathcal{F}_{h, r}} \bigl|\frac{1}{\sqrt{N}} \sum_{i=1}^N \varepsilon_i u(X_i)\bigr| \le \kappa \sqrt{N} r\bigr\}$ and $r_M(\kappa, h) = \inf\bigl\{r > 0 : \mathbb{E}\sup_{u \in \mathcal{F}_{h, r}} \bigl|\frac{1}{\sqrt{N}} \sum_{i=1}^N \varepsilon_i u(X_i)(h(X_i) - Y_i)\bigr| \le \kappa \sqrt{N} r^2\bigr\}$, and set

$$
r^*(f^*) = \max\bigl\{\lambda_Q(c_1, c_2, f^*),\; \lambda_M(c_1 / \sigma, c_2, f^*),\; r_E(c_1, f^*),\; r_M(c_1, f^*)\bigr\}.
$$

Then (Lugosi–Mendelson Theorem 2.10) there exist constants $c, c_0, c_1, c_2 > 0$ depending only on $L$ such that for any $r \ge 2 r^*(f^*)$, a median-of-means tournament procedure taking $(X_i, Y_i)_{i=1}^N$ together with $(L, \sigma, r)$ outputs $\hat{f} \in \mathcal{F}$ satisfying, with probability at least $1 - \exp(-c_0 N \min\{1, \sigma^{-2} r^2\})$,

$$
\|\hat{f} - f^*\|_{L^2} \le c r \qquad \text{and} \qquad \mathbb{E}\bigl[(\hat{f}(X) - Y)^2 \mid D_N\bigr] \le \mathbb{E}\bigl[(f^*(X) - Y)^2\bigr] + (c r)^2.
$$

## Depends on

- [Mendelson's quadratic radius](mendelson-quadratic-radius.md) for $r_E$ at the center $f^*$ (Lugosi and Mendelson, arXiv:1608.00757v1, pp. 6 and 8, Definition 2.7).
- [Median amplification](../../../../../Probability/concentration-inequalities/median-of-means-amplification/measure-real-sample-median-not-mem-icc-l.md)

## Proof depends on

- [Rademacher bound above the quadratic radius](mendelson-radii-above-the-quadratic-threshold.md) for (5.2) (Lugosi and Mendelson, arXiv:1608.00757v1, §5, pp. 23–24).
- [Quadratic and multiplier decomposition of squared excess risk](quadratic-and-multiplier-excess-risk-decomposition.md) for the comparison on each block (Lugosi and Mendelson, arXiv:1608.00757v1, §5.1, p. 25).
- [Median amplification](../../../../../Probability/concentration-inequalities/median-of-means-amplification/measure-real-sample-median-not-mem-icc-l.md)
- [Hoeffding's inequality for averages of bounded variables](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-avg-sub-ge-le.md)

## Expansion

A complete expansion structures the proof of Lugosi and Mendelson (2020, *JEMS* / arXiv:1608.00757, Theorem 2.10) into three stages:

1. **Distance oracle by majority block-quadratic wins.** Construct a preliminary tournament estimating $L^2(\mu)$ distances up to a constant factor using the small-ball lower bound on a majority of blocks.
2. **Block-wise multiplier comparison.** Using the $L_4$–$L_2$ equivalence on both $\mathcal{F} - \mathcal{F}$ and $\mathcal{F} - Y$ and known $\sigma$, show that for $r \ge 2 r^*(f^*)$, $f^*$ defeats every candidate at distance exceeding $c r$ on a majority of blocks with probability at least $1 - \exp(-c_0 N \min\{1, \sigma^{-2} r^2\})$.
3. **Radius minimization.** Conclude that any tournament winner $\hat{f} \in \mathcal{F}$ obeys both the $L^2$ error bound $c r$ and the excess squared-risk bound $(c r)^2$.

- Define, for a block length $1 \le \ell \le N$ with $k = N/\ell$ blocks $I'_1, \dots, I'_k$ partitioning $\{1, \dots, N\}$ into intervals of size $\ell$, $\mathrm{Med}_\ell(v)$ for $v \in \mathbb R^N$ as the median of the block means $\bigl(\ell^{-1}\sum_{i \in I'_j} v_i\bigr)_{j=1}^k$, taking the smallest median when it is not unique, and, for the sample $C_N = (X_i)_{i=1}^N$, $\Phi_{C_N}(f, h) = \mathrm{Med}_\ell\bigl((|f(X_i) - h(X_i)|)_{i=1}^N\bigr)$ for $f, h \in \mathcal F$ (Lugosi and Mendelson, 2016, arXiv:1608.00757v1, p. 12 and Definition 3.1 and the display after it, pp. 13–14).
- Prove that, for $q > 2$ and $L \ge 1$ with $\|f\|_{L^q} \le L\|f\|_{L^2}$ for every $f$ in the span of $\mathcal F$, there are constants $\kappa, \eta, \ell, c > 0$ and $0 < \alpha < 1 < \beta$, depending only on $q$ and $L$, such that with $d^* = \max\{\lambda_Q(\kappa, \eta, f^*), r_E(\kappa, f^*)\}$ and any $r \ge d^*$, with probability at least $1 - 2e^{-cN}$, every $f \in \mathcal F$ satisfies $\beta^{-1}\Phi_{C_N}(f, f^*) \le \|f - f^*\|_{L^2} \le \alpha^{-1}\Phi_{C_N}(f, f^*)$ if $\Phi_{C_N}(f, f^*) \ge \beta r$, and $\|f - f^*\|_{L^2} \le (\beta/\alpha) r$ otherwise (stated without proof in Lugosi and Mendelson, 2016, arXiv:1608.00757v1, Proposition 3.2, p. 14).
- Prove that, with $\Psi_{h,f} = (h(X) - f(X))(f(X) - Y)$, every $f \in \mathcal F$ and $\gamma, t > 0$ with $\mathbb E\Psi_{f^*,f} \ge -\gamma t^2$ satisfy $\mathbb E(f(X) - Y)^2 - \mathbb E(f^*(X) - Y)^2 \le 2\gamma t^2$ (Lugosi and Mendelson, 2016, arXiv:1608.00757v1, Lemma 3.6, pp. 15–16).

## Sources

- G. Lugosi and S. Mendelson, *Risk minimization by median-of-means tournaments*, Journal of the European Mathematical Society 22(3) (2020), 925–965 (arXiv:1608.00757, Assumption 2.1, Definitions 2.2 and 2.4, Equations (2.1)–(2.2) and (2.5)–(2.7), and Theorem 2.10). <https://doi.org/10.4171/JEMS/937>
- arXiv:1608.00757v1 (2016), read; published as G. Lugosi and S. Mendelson, J. Eur. Math. Soc. (JEMS) (2020).
