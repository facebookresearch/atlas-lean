# Quasi-hyperbolic discounted utility

Fix a final period $T \in \mathbb{N}$, a *short-term discount factor* $\beta$ and a *long-term discount factor* $\delta$ with $0 < \beta \le 1$ and $0 < \delta \le 1$. A utility stream is a sequence $u = (u_0, u_1, \dots, u_T)$ of real numbers, where $u_s$ is the instantaneous utility in period $s$. For a period $t$ with $0 \le t \le T$, the quasi-hyperbolic discounted utility of $u$ evaluated at period $t$ is

$$U_t^{\beta, \delta}(u) = u_t + \beta \sum_{\tau = 1}^{T - t} \delta^{\tau} u_{t + \tau} = u_t + \beta\delta\, u_{t+1} + \beta\delta^2 u_{t+2} + \dots + \beta\delta^{T-t} u_T .$$

Periods before $t$ do not enter $U_t^{\beta, \delta}(u)$. At the final period the sum is empty and $U_T^{\beta, \delta}(u) = u_T$. The case $\beta = 1$ is exponential discounted utility, $U_t^{1, \delta}(u) = \sum_{\tau = 0}^{T - t} \delta^{\tau} u_{t + \tau}$. At period $t$ the decision maker ranks utility streams by $U_t^{\beta, \delta}$: a stream $u$ is weakly preferred to a stream $v$ at period $t$ when $U_t^{\beta, \delta}(u) \ge U_t^{\beta, \delta}(v)$.

## Remarks

The source's claims beyond the statement above. The usual assumptions are $\beta < 1$ and $\delta$ close to $1$; for example, with $\beta = 2/3$ and $\delta = 1$ every future period receives the weight $2/3$ relative to the current period, so all discounting falls between the present and the future (slide 41). The source writes the sums without a final period; the finite final period $T$, which keeps every sum finite, is this page's convention.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Lifetime utility along the budget line](lifetime-utility.md): the two-period exponential case, where $\beta$ denotes the ordinary discount factor.
- [Quasi-hyperbolic discounting axioms](../../choice-and-utility/risk-and-time-preferences/quasi-hyperbolic-discounting-axioms/README.md): a related infinite-horizon representation, $u(x_0) + \sum_{t \ge 1} \delta^t v(x_t)$ with $0 < \delta < 1$, which has separate utility functions $u$ and $v$ for present and future consumption.

## Sources

- F. Schilbach, *14.13 Psychology and Economics*, MIT OpenCourseWare, spring 2020, Lectures 3 and 4, "Time Preferences (Theory)" (slides dated 10 and 12 February 2020): slide 11 (exponential discounted utility), slide 40 (exponential and quasi-hyperbolic discounting at period $t$, with $0 < \beta \le 1$ and $0 < \delta \le 1$) and slide 41 (the usual parameter assumptions and the example $\beta = 2/3$, $\delta = 1$). <https://ocw.mit.edu/courses/14-13-psychology-and-economics-spring-2020/resources/mit14_13s20_lec3_4/>
- P. A. Samuelson, "A note on measurement of utility", *Review of Economic Studies* 4(2) (1937), 155–161, <https://doi.org/10.2307/2967612> (not read; unverified); slide 11 attributes exponential discounted utility to this paper.
- D. Laibson, "Golden eggs and hyperbolic discounting", *Quarterly Journal of Economics* 112(2) (1997), 443–478, <https://doi.org/10.1162/003355397555253> (not read; unverified); slides 40 and 41 attribute the quasi-hyperbolic form to this paper.
