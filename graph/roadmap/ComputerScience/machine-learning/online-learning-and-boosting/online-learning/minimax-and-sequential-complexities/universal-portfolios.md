# Cover universal portfolios

Cover's universal portfolio achieves, on every sequence of stock price relatives, wealth within a polynomial factor of the best constant-rebalanced portfolio in hindsight, so its exponential growth rate matches the best one.

**Theorem (Cover, 1991; Cover–Ordentlich, 1996).** Let $m \ge 2$ stocks have price relatives $x_1, x_2, \ldots \in (0, \infty)^m$, let $\Delta_m = \{w \in [0,1]^m : \sum_j w_j = 1\}$, and for $w \in \Delta_m$ let $S_n(w) = \prod_{i=1}^n \langle w, x_i \rangle$ be the wealth of the constant-rebalanced portfolio $w$ after $n$ periods and $S_n^* = \max_{w \in \Delta_m} S_n(w)$. The universal portfolio invests in period $i + 1$ according to $\hat w_{i+1} = \int_{\Delta_m} w\, S_i(w)\, \mu(dw) \big/ \int_{\Delta_m} S_i(w)\, \mu(dw)$, with $\mu$ the uniform probability measure on $\Delta_m$ and $\hat w_1$ its barycenter, and has wealth $\hat S_n = \prod_{i=1}^n \langle \hat w_i, x_i \rangle$. Then for every $n \ge 1$ and every sequence of price relatives,

$$
\frac{\hat S_n}{S_n^*} \ge \frac{1}{(n+1)^{m-1}} ,
$$

so in particular $\frac1n\ln S_n^* - \frac1n\ln\hat S_n \le \frac{(m-1)\ln(n+1)}{n} \to 0$.

## Expansion

The universal portfolio's wealth equals the $\mu$-average of the wealths of all constant-rebalanced portfolios: $\hat S_n = \int_{\Delta_m} S_n(w)\,\mu(dw)$, by induction on $n$ using the definition of $\hat w_{i+1}$. Let $w^*$ attain $S_n^*$. For $w = (1 - \alpha)w^* + \alpha z$ with $z \in \Delta_m$, each factor satisfies $\langle w, x_i \rangle \ge (1 - \alpha)\langle w^*, x_i \rangle$, so $S_n(w) \ge (1 - \alpha)^n S_n^*$ on a set of $\mu$-measure $\alpha^{m-1}$. Integrating this bound over $\alpha \in [0, 1]$, as in the analyses of Cover–Ordentlich and Blum–Kalai, gives $\hat S_n \ge S_n^*\,(m-1)\int_0^1(1-\alpha)^n\alpha^{m-2}\,d\alpha = S_n^*\,\binom{n+m-1}{m-1}^{-1} \ge S_n^*/(n+1)^{m-1}$.

Key unstated prerequisites needed before this node is ready for formalization:

- Constant-rebalanced portfolios and the identity $\hat S_n = \int S_n(w)\,\mu(dw)$.
- Volume of shrunken simplices around the optimum and the averaging argument.

## Depends on

- [Online Newton Step for exp-concave losses](../../online-newton-step-for-exp-concave-losses.md)

## Proof depends on

- [Online Newton Step for exp-concave losses](../../online-newton-step-for-exp-concave-losses.md)
- [Regret of multiplicative weights: $\eta \sum |\ell| + \ln n/\eta$ and $2\sqrt{T \ln n}$ at every horizon](../../regret-in-the-experts-setting/multiplicative-weights-regret-bound.md)

## Sources

- T. M. Cover, "Universal portfolios", Mathematical Finance 1(1) (1991), 1–29, [doi:10.1111/j.1467-9965.1991.tb00002.x](https://doi.org/10.1111/j.1467-9965.1991.tb00002.x) (definition of the universal portfolio and its asymptotic optimality); T. M. Cover and E. Ordentlich, "Universal portfolios with side information", IEEE Transactions on Information Theory 42(2) (1996), 348–363, [doi:10.1109/18.485708](https://doi.org/10.1109/18.485708) (the bound $\hat S_n/S_n^* \ge (n+1)^{-(m-1)}$ for the uniform prior); A. Blum and A. Kalai, "Universal portfolios with and without transaction costs", Machine Learning 35(3) (1999), 193–205, [doi:10.1023/A:1007530728748](https://doi.org/10.1023/A:1007530728748) (elementary proof of the wealth-ratio bound).
