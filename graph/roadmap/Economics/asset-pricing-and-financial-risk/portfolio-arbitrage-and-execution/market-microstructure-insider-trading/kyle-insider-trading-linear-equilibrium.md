# Kyle Insider Trading Linear Equilibrium

Work in the single-auction Kyle model with liquidation value of mean $p_0$ and variance $\Sigma_0$ and noise trading of variance $\sigma_u^2$.

**Theorem (Kyle, 1985).** There is a unique linear equilibrium. In it the insider's order and the price are

$$
X(\tilde{v})=\beta(\tilde{v}-p_0),\qquad P(\tilde{y})=p_0+\lambda\tilde{y},\qquad \beta=\Bigl(\frac{\sigma_u^2}{\Sigma_0}\Bigr)^{1/2},\qquad \lambda=\frac{1}{2}\Bigl(\frac{\Sigma_0}{\sigma_u^2}\Bigr)^{1/2}.
$$

The insider's unconditional expected profit is $\frac{1}{2}(\Sigma_0\sigma_u^2)^{1/2}$, the conditional variance of the liquidation value given the order flow is $\operatorname{var}(\tilde{v}\mid\tilde{y})=\frac{1}{2}\Sigma_0$, so that half of the insider's private information is incorporated into the price, and the market depth $1/\lambda$ is proportional to the amount of noise trading.

## Depends on

- [Kyle Sequential Auction Model](kyle-sequential-auction-model.md)

## Proof depends on

- [Kyle Sequential Auction Model](kyle-sequential-auction-model.md)

## Proof route

Suppose $P(y)=\mu+\lambda y$ with $\lambda>0$. Given $\tilde{v}=v$, the insider's expected profit from the order $x$ is $(v-\mu-\lambda x)x$, a strictly concave quadratic maximized at $x=\beta(v-\mu)$ with $\beta=1/(2\lambda)$; if $\lambda\le 0$ the profit is unbounded and no equilibrium exists. Suppose next $X(v)=\alpha+\beta v$. Then $(\tilde{v},\tilde{y})$ is jointly normal, and market efficiency requires the regression

$$
E[\tilde{v}\mid\tilde{y}]=p_0+\frac{\beta\Sigma_0}{\beta^2\Sigma_0+\sigma_u^2}\bigl(\tilde{y}-\alpha-\beta p_0\bigr).
$$

Matching coefficients gives $\lambda=\beta\Sigma_0/(\beta^2\Sigma_0+\sigma_u^2)$ and $\mu=p_0$, hence $\alpha=-\beta p_0$. Substituting $\lambda=1/(2\beta)$ yields $\beta^2\Sigma_0=\sigma_u^2$, whose unique positive root gives the stated $\beta$ and $\lambda$. The expected profit and the conditional variance are then

$$
E\bigl[(\beta-\lambda\beta^2)(\tilde{v}-p_0)^2\bigr]=\frac{\beta\Sigma_0}{2},\qquad \Sigma_0-\frac{\beta^2\Sigma_0^2}{\beta^2\Sigma_0+\sigma_u^2}=\frac{\Sigma_0}{2}.
$$

## Sources

- Albert S. Kyle, "Continuous Auctions and Insider Trading", *Econometrica* 53(6):1315–1335, 1985, [doi:10.2307/1913210](https://doi.org/10.2307/1913210).
