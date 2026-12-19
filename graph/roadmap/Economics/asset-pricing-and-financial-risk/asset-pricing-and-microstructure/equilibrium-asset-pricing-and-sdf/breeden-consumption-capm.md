# Breeden consumption CAPM

In a continuous-time economy with diffusion prices and state variables, equilibrium instantaneous expected excess returns are proportional to their covariance with aggregate consumption, so a single consumption beta replaces the multiple betas of the intertemporal CAPM.

**Setting.** Asset prices follow Ito processes $dP_i/P_i=\mu_i\,dt+\sigma_i^\top dW$, $i=1,\dots,n$, with instantaneous riskless rate $r$, all coefficients functions of a diffusion state vector $s$. Consumers $k=1,\dots,K$ with homogeneous beliefs maximize time-additive expected utility with strictly increasing, strictly concave, twice continuously differentiable period utilities $u_k(c,t)$; each optimal consumption is $c^k=c^k(W^k,s,t)$, twice continuously differentiable and interior. Let $C=\sum_kc^k$ be aggregate consumption and $T=\sum_kT^k$ aggregate absolute risk tolerance, where $T^k=-u_k'(c^k,t)/u_k''(c^k,t)>0$.

**Theorem (Breeden 1979).** For every asset $i$,

$$
\mu_i-r=\frac{1}{T}\,\frac{\operatorname{Cov}_t(dP_i/P_i,\,dC)}{dt},
$$

and for any portfolio $M$ with nonzero instantaneous covariance with $dC$, writing $\beta_{jC}=\operatorname{Cov}_t(dP_j/P_j,dC/C)/\operatorname{Var}_t(dC/C)$,

$$
\mu_i-r=\frac{\beta_{iC}}{\beta_{MC}}\,(\mu_M-r).
$$

The pricing kernel is proportional to marginal utility of consumption, consistent with a [stochastic discount factor](stochastic-discount-factor.md) representation.

## Expansion

- From each consumer's Bellman equation, excess returns are linear in covariances with wealth and with the state variables, with weights given by derivatives of the indirect utility $J^k$.
- The envelope condition $u_k'=J^k_W$ and Ito's formula for $c^k(W^k,s,t)$ convert these into $\mu-r\mathbf{1}=(T^k)^{-1}\operatorname{Cov}_t(dP/P,dc^k)/dt$.
- Multiply by $T^k$, sum over consumers and divide by $T$; apply the same identity to portfolio $M$ and take ratios to obtain the beta form.

## Depends on

- [Stochastic discount factor](stochastic-discount-factor.md)

## Proof depends on

- [Merton intertemporal CAPM](merton-icapm-multibeta.md)
- [Stochastic discount factor](stochastic-discount-factor.md)

## Sources

- [Breeden, An intertemporal asset pricing model with stochastic consumption and investment opportunities (1979)](https://doi.org/10.1016/0304-405x(79)90016-3)
