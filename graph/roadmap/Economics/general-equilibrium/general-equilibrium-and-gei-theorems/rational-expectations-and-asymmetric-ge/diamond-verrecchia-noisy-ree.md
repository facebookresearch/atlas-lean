# Diamond-Verrecchia noisy rational expectations

With finitely many CARA traders holding diverse normal signals and privately known random endowments of a risky asset, there is a unique linear rational expectations equilibrium, and its price is a noisy sufficient statistic for the traders' aggregate information.

**Setting.** There are $N\ge 2$ traders. A risky asset pays $\theta\sim N(\bar\theta,1/\tau_\theta)$ and a riskless numeraire has price $1$. Trader $i$ observes $y_i=\theta+\varepsilon_i$ with $\varepsilon_i\sim N(0,1/\tau_\varepsilon)$ i.i.d., and is endowed with $w_i\sim N(\bar w,1/\tau_w)$ units of the risky asset, i.i.d. and known only to her; the primitive random variables $\theta$, $(\varepsilon_i)_i$ and $(w_i)_i$ are mutually independent, and all precisions are positive. Traders have CARA utility with common absolute risk aversion $a>0$, take prices as given, and condition on $(y_i,w_i,P)$. A price function is linear if it is affine in $(y_1,\dots,y_N,w_1,\dots,w_N)$.

**Theorem (Diamond and Verrecchia 1981).** There is exactly one rational expectations equilibrium with a linear price function. Its price is a strictly increasing affine function of the statistic

$$
Q=\sum_{j=1}^{N}\big(\tau_\varepsilon y_j-a\,w_j\big),
$$

so the price reveals the average signal only up to the noise $-(a/\tau_\varepsilon)\bar w_N$, where $\bar w_N$ is the average endowment, and trader $i$'s information $(y_i,w_i,P)$ is equivalent to $(y_i,w_i,Q-\tau_\varepsilon y_i+a w_i)$.

## Expansion

- Conjecture $P=\alpha+\beta Q$ with $\beta>0$ and compute each trader's posterior of $\theta$ given $y_i$ and the residual statistic $Q-\tau_\varepsilon y_i+aw_i$.
- Substitute CARA demands into the clearing condition $\sum_i x_i=\sum_i w_i$ and check that the price is affine in $Q$ alone.
- Match coefficients to obtain a scalar fixed-point equation and show it has a unique solution with $\beta>0$.
- Show any linear equilibrium price must load on signals and endowments in the ratio $\tau_\varepsilon:(-a)$, giving uniqueness in the linear class.

## Depends on

- [Noisy rational expectations price function](noisy-ree-price-function.md)

## Proof depends on

None.

## Sources

- Diamond, D. W. and Verrecchia, R. E. (1981). [Information aggregation in a noisy rational expectations economy, *Journal of Financial Economics* 9, 221-235](https://doi.org/10.1016/0304-405x(81)90026-x).
