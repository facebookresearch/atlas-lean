# Sufficient conditions for integral monotonicity

In a regular Markov environment, with $D^{\chi,\Gamma}_{it}$ and $\chi \circ \hat\theta_{it}$ as in [integral monotonicity characterizes implementable allocation rules](integral-monotonicity-characterizes-implementable-dynamic-allocation-rules.md), each of the following conditions on an allocation rule $\chi$ and a belief system $\Gamma$ implies integral monotonicity; each implies the one before it:

(1) *Single crossing*: for all $i$, $t$, $\theta^{t-1}$, $\hat\theta_{it}$ and almost every $\theta_{it}$,

$$
\big[D^{\chi,\Gamma}_{it}(\theta^{t-1}, \theta_{it}) - D^{\chi\circ\hat\theta_{it},\Gamma}_{it}(\theta^{t-1}, \theta_{it})\big](\theta_{it} - \hat\theta_{it}) \ge 0
$$

.

(2) *Average monotonicity*: for all $i$, $t$ and $(\theta^{t-1}, \theta_{it})$, $D^{\chi\circ\hat\theta_{it},\Gamma}_{it}(\theta^{t-1}, \theta_{it})$ is nondecreasing in $\hat\theta_{it}$.

(3) *Ex post monotonicity*: agent kernels do not depend on allocations (Condition F-AUT: $F_{it}(\theta^{t-1}_i, x^{t-1}_i)$ does not depend on $x^{t-1}_i$), and for all $i$, $t$ and $\theta$,

$$
\sum_{\tau \ge t} I_{i,(t),\tau}(\theta^\tau_i)\,\partial U_i\big(\theta, \chi(\hat\theta_{it}, \theta_{i,-t}, \theta_{-i})\big)/\partial\theta_{i\tau}
$$

is nondecreasing in $\hat\theta_{it}$.

(4) *Strong monotonicity*: F-AUT holds, Condition F-FOSD holds ($F_{it}(\theta_{it} \mid \theta^{t-1}_i, x^{t-1}_i)$ is nonincreasing in $\theta^{t-1}_i$ for all $t \ge 1$, $\theta_{it}$, $x^{t-1}_i$), and for all $i$, $t$ and $\theta_{-i}$: $X_{it} \subseteq \mathbb{R}^m$, $U_i(\theta, x)$ has increasing differences in $(\theta_i, x_i)$ and does not depend on $x_{-i}$, and $\chi_i(\theta)$ is nondecreasing in $\theta_i$.

## Proof sketch

Single crossing makes the integrand of integral monotonicity of one sign on each side of $\hat\theta_{it}$, so the oriented integral is nonnegative. Average monotonicity implies single crossing because $D^{\chi,\Gamma}_{it}(\theta^{t-1}, \theta_{it})$ $= D^{\chi\circ\theta_{it},\Gamma}_{it}(\theta^{t-1}, \theta_{it})$. Under F-AUT, $D^{\chi\circ\hat\theta_{it},\Gamma}_{it}$ is the expectation of the sum in item 3, so ex post monotonicity implies average monotonicity. Under F-FOSD the impulse responses are nonnegative, so increasing differences and a nondecreasing $\chi_i$ make each term of that sum nondecreasing, which gives ex post monotonicity.

## Depends on

- [Integral monotonicity characterizes implementable allocation rules in Markov environments](integral-monotonicity-characterizes-implementable-dynamic-allocation-rules.md)
- [Regular dynamic environment](regular-dynamic-environment.md)

## Proof depends on

None.

## Sources

- Alessandro Pavan, Ilya Segal and Juuso Toikka, "Dynamic Mechanism Design: A Myersonian Approach", Econometrica 82(2) (2014), 601–653, doi:10.3982/ECTA10269, Section 3.3.1, Conditions F-AUT and F-FOSD, Corollary 1 and the discussion after it (pp. 623–624).
