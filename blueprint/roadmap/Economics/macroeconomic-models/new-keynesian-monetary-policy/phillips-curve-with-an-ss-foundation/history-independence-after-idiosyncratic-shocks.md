# History independence after idiosyncratic shocks

In the [island economy with Ss price setting](island-economy-with-ss-price-setting.md):

**Proposition 1.** Suppose that (a) $b$ is second order in $\varsigma$, so that $\ln\mu^L_t - \ln\mu^*_t$ and $\ln\mu^H_t - \ln\mu^*_t$ are first order, and (b) $\phi > 4q + 2m$.
Then the expected value at date $t$ of an optimal policy after an idiosyncratic shock at date $t + 1$,

$$E\bigl\{e^{(\varepsilon-1)\xi_{t+1}}v(\tilde\mu_{t+1}, \Omega_{t+1})\bigr\},$$

is independent of the current value of $\mu_t$ to a second order. In particular, the firm can treat its objective as

$$\bar v\Bigl(\frac{Q_t}{W_t/X_t}, \Omega_t\Bigr) = \Pi_t + \alpha\beta E_t\Bigl\{\Lambda_{t,t+1}\bar v\Bigl(\frac{Q_t}{W_{t+1}/X_{t+1}}, \Omega_{t+1}\Bigr)\Bigr\} + [\text{terms independent of } \mu_t] + \mathcal{O}^3(\lVert\varsigma\rVert) .$$

The source proves this in its Appendix A. The shock leaves the log markup uniformly distributed on an interval of length $\phi$ that contains
$[\ln\mu^L_{t+1}, \ln\mu^H_{t+1}]$, so the distribution after the period-$t + 1$ decision does not depend on $\mu_t$. The remaining dependence enters through a term
bounded by $b$ times a first-order factor, which is third order. The source states the conclusion in its order-of-magnitude sense, as recorded here; no
sharper quantitative form is stated.

## Depends on

- [Island economy with Ss price setting](island-economy-with-ss-price-setting.md)

## Proof depends on

None.

## Sources

- M. Gertler and J. Leahy, "A Phillips curve with an Ss foundation", *Journal of Political Economy* 116(3):533–572, 2008, <https://doi.org/10.1086/589522>, Section IV.B.1, Proposition 1 and equation (20) (p.547), and Appendix A, Proof of Proposition 1 (pp.562–564).
