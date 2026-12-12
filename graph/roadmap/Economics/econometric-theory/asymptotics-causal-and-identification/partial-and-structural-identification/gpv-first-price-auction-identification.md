# Guerre-Perrigne-Vuong identification and optimal estimation of first-price auctions

Guerre, Perrigne and Vuong showed that in symmetric independent private values first-price auctions each private value is an explicit function of the bid and the bid distribution, identifying the value distribution nonparametrically with testable restrictions and a rate-optimal two-step kernel estimator.

**Setting.** $L$ independent auctions, each with $I\ge 2$ risk-neutral bidders whose private values are independent draws from a CDF $F$ with density $f$ on $[\underline v,\bar v]$, $f$ bounded away from zero and having $R\ge 1$ continuous derivatives. Bidders play the symmetric Bayesian Nash equilibrium, whose strictly increasing strategy induces a bid CDF $G$ with density $g>0$ on its support.

**Theorem (Guerre, Perrigne and Vuong 2000).** Each value satisfies

$$
v=\xi(b)=b+\frac{G(b)}{(I-1)g(b)},
$$

so $F$ is identified from $G$ as the law of $\xi(b)$. For the absolutely continuous, interval-support model of Guerre, Perrigne and Vuong (2000, Theorem 1), with nonbinding reservation price, rationalizability requires and is implied by i.i.d. bids and a strictly increasing $\xi$ with a differentiable inverse on its value support. To rationalize bids in the smoother bounded class used for the rate result, the recovered law $F=G\circ\xi^{-1}$ must additionally have the required finite support and positive smooth density. The two-step estimator, which applies $\xi$ with kernel estimates of $G$ and $g$ to obtain pseudo-values and then estimates $f$ by a kernel with suitable boundary trimming, converges uniformly on compact interior subsets at the rate

$$
\Big(\frac{L}{\log L}\Big)^{-R/(2R+3)},
$$

which is the optimal rate for this problem.

## Expansion

- Differentiate the equilibrium first-order condition and change variables to obtain the inverse bid function $\xi$.
- Characterize the rationalizable bid distributions through monotonicity of $\xi$.
- Derive uniform rates for the two-step estimator, accounting for the extra derivative in $g$, and prove a matching minimax lower bound.

## Depends on

None.

## Proof depends on

None.

## Sources

- [E. Guerre, I. Perrigne and Q. Vuong, Optimal Nonparametric Estimation of First-price Auctions, Econometrica 68 (2000), 525-574](https://doi.org/10.1111/1468-0262.00123)
