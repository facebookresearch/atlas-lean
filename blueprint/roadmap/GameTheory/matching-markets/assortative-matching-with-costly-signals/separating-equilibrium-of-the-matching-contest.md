# Separating equilibrium of the matching contest

In the [matching contest](matching-contests-with-costly-signals.md) with $n \ge k \ge 2$, write $f_{(i,m)}$ for the density of the $i$-th lowest of $m$ independent draws from $F$, with $f_{(0,m)} = 0$, and $g_{(i,m)}$ likewise for $G$. Write $\mathbb E X_{(i,n)}$ and $\mathbb E Y_{(j,k)}$ for the expected $i$-th lowest of $n$ draws from $F$ and $j$-th lowest of $k$ draws from $G$. Let

$$\beta(x) = \int_0^x s \Big[\sum_{i=n-k+1}^{n-1} \big(f_{(i-1,n-1)}(s) - f_{(i,n-1)}(s)\big)\, \mathbb E Y_{(k-n+i,k)}\Big]\, ds + \int_0^x s\, f_{(n-1,n-1)}(s)\, \mathbb E Y_{(k,k)}\, ds,$$

and let $\gamma$ be the women's function obtained in the same way, $\gamma(y) = \int_0^y s \big[\sum_{i=1}^{k-1} \big(g_{(i-1,k-1)}(s) - g_{(i,k-1)}(s)\big)\, \mathbb E X_{(n-k+i,n)}\big]\, ds + \int_0^y s\, g_{(k-1,k-1)}(s)\, \mathbb E X_{(n,n)}\, ds$. Then $\beta$ and $\gamma$ are strictly increasing, and the profile in which every man signals $\beta(x)$ and every woman signals $\gamma(y)$ is a symmetric strictly separating equilibrium of the matching contest.

The source writes $\gamma$ only as "the analogously derived signalling function"; the formula above is that derivation for women, every one of whom is matched since $n \ge k$. The source states only $n \ge k$. With $k = 1$ the formula gives $\gamma \equiv 0$, and with $n = 1$ also $\beta \equiv 0$, so the equilibrium is not strictly separating; this page therefore assumes $k \ge 2$.

## Depends on

- [Matching contests with costly signals](matching-contests-with-costly-signals.md)

## Proof depends on

- [Derivative of an interval integral at the upper endpoint](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): the integrands defining $\beta$ are continuous, so $\beta'(z) = z H'(z)$, where $H(z) = \sum_{i=n-k+1}^{n} F^n_i(z)\, \mathbb E Y_{(k-n+i,k)}$ is the expected partner quality of a man who is ranked as type $z$, with $F^n_i(z)$ the probability that exactly $i - 1$ of the other $n - 1$ men have lower types.
- [Chain rule for derivatives of functions of one variable](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): $H$ is a polynomial in $F(z)$ with $F' = f$. When the other men use $\beta$, a man of type $x$ who signals $\beta(z)$ gets $U(z) = x H(z) - \beta(z)$, and $U'(z) = (x - z) H'(z)$.
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md): $H'(z) > 0$ for $0 < z < \tau_F$, because $H'(z) = \sum_{i=n-k+1}^{n-1} f_{(i,n-1)}(z) \big(\mathbb E Y_{(k-n+i+1,k)} - \mathbb E Y_{(k-n+i,k)}\big) + f_{(n-k,n-1)}(z)\, \mathbb E Y_{(1,k)}$. The sum is nonempty since $k \ge 2$, every density $f_{(i,n-1)}$ with $1 \le i \le n - 1$ is positive there, as $0 < F(z) < 1$ and $f > 0$, the expected order statistics strictly increase, and the last term is nonnegative. So $\beta' > 0$ on $(0, \tau_F)$ and $\beta$ is strictly increasing. Moreover $U' \ge 0$ below $x$ and $U' \le 0$ above $x$, and the mean value theorem gives $U(x) \ge U(z)$ for every type $z$.

Since $\beta$ is continuous and increasing with $\beta(0) = 0$, every signal below $\sup \beta$ equals $\beta(z)$ for some $z$. If $\sup \beta = \lim_{z \to \tau_F} \beta(z)$ is finite, a signal $b \ge \sup \beta$ wins the highest rank with probability one and gives $x\, \mathbb E Y_{(k,k)} - b \le \lim_{z \to \tau_F} \big(x H(z) - \beta(z)\big) \le U(x)$, as $H(z) \to \mathbb E Y_{(k,k)}$. The same argument applies to women, with $\mathbb E X_{(n-k+i,n)}$ strictly increasing in $i$ and the women's sum nonempty since $k \ge 2$. The source argues the second-order condition by an integration by parts; this derivative argument replaces it. The strict increase of expected order statistics, which the source cites as a stochastic ordering, follows from $Y_{(j,k)} \le Y_{(j+1,k)}$ with ties of probability zero.

## Sources

- Heidrun C. Hoppe, Benny Moldovanu and Aner Sela, "The theory of assortative matching based on costly signals", Review of Economic Studies 76 (2009), 253–281, Proposition 1 and equation (1) (Section 3.1), and its proof (Appendix B). <https://doi.org/10.1111/j.1467-937X.2008.00517.x>
