# Epstein–Zin and Kreps–Porteus recursive preferences theorem

Expected-utility preferences over temporal lotteries that are consistent across periods are exactly the recursive expected utility preferences, preference for early resolution of uncertainty corresponds to convex aggregators, and with constant-elasticity aggregators an infinite-horizon recursive utility exists and is unique.

**Setting.** Let $T$, $Z_t$, $D_t$, the degenerate lotteries $\delta_{(z,d)}$, the expectations $E_p[\cdot]$, recursive expected utility representations, $C$, $\mathcal{M}(\cdot)$ and the space $(D, \psi)$ of infinite-horizon temporal lotteries be as in the temporal lottery model. The axioms on a family of relations $\succsim_t$ on $D_t$, $t = 1, \dots, T$, are:

- **KP1** each $\succsim_t$ is complete and transitive;
- **KP2** if $p \succ_t q \succ_t r$, there are $\alpha, \beta \in (0,1)$ with $\alpha p + (1-\alpha) r \succ_t q \succ_t \beta p + (1-\beta) r$;
- **KP3** if $p \succ_t q$ and $\alpha \in (0,1]$, then $\alpha p + (1-\alpha) r \succ_t \alpha q + (1-\alpha) r$ for every $r \in D_t$;
- **KP4 (temporal consistency)** for $t \lt T$, $z \in Z_t$ and $d, d' \in D_{t+1}$: $\delta_{(z,d)} \succsim_t \delta_{(z,d')} \iff d \succsim_{t+1} d'$.

For $t \lt T$, $\succsim_t$ *weakly prefers early resolution of uncertainty* if for all $z \in Z_t$, $d, d' \in D_{t+1}$ and $\alpha \in [0,1]$

$$\alpha\,\delta_{(z,d)} + (1-\alpha)\,\delta_{(z,d')} \succsim_t \delta_{(z,\ \alpha d + (1-\alpha) d')}.$$

**Theorem (Kreps–Porteus 1978; Epstein–Zin 1989).**

1. A family $(\succsim_t)_{t=1}^{T}$ satisfies KP1–KP4 if and only if it has a recursive expected utility representation $(U_t, u_t)$.
2. Given such a representation and $t \lt T$, $\succsim_t$ weakly prefers early resolution of uncertainty if and only if $u_t(z, \cdot)$ is convex on $I_{t+1}$ for every $z \in Z_t$.
3. Let $0 \lt \beta \lt 1$ and let $\rho, \alpha$ be nonzero real numbers less than $1$. There is a unique continuous function $U\colon D \to (0, \infty)$ such that, writing $U(c, m)$ for $U(\psi^{-1}(c, m))$, for every $(c, m) \in C \times \mathcal{M}(D)$

    $$U(c, m) = \Big[ (1-\beta)\,c^{\rho} + \beta \Big( \int_D U^{\alpha}\,dm \Big)^{\rho/\alpha} \Big]^{1/\rho},$$

    and $U$ takes values in $C$.

In part 3, $1/(1-\rho)$ is the elasticity of intertemporal substitution and $1-\alpha$ the relative risk aversion, which the recursion separates. The natural logarithmic limits are as follows: as $\rho \to 0$ the recursion becomes $\log U(c, m) = (1-\beta) \log c + \frac{\beta}{\alpha} \log \int_D U^{\alpha}\,dm$, and as $\alpha \to 0$ the certainty equivalent $\bigl(\int_D U^{\alpha}\,dm\bigr)^{1/\alpha}$ becomes $\exp \int_D \log U\,dm$.

## Depends on

- [Temporal lotteries and the recursive utility model](temporal-lotteries-and-recursive-utility-model.md)
- [Rational preference relation](../preference-relations-and-choice/preference.md)

## Proof depends on

- [Temporal lotteries and the recursive utility model](temporal-lotteries-and-recursive-utility-model.md)
- [Expected-utility theorem with closed mixture contours for a bundled preference](../von-neumann-morgenstern-expected-utility-theorem/exists-is-expected-utility-representatio-2-2.md)

## Expansion

- Part 1: apply the mixture-space expected utility theorem to each $\succsim_t$ on $D_t$ to get $U_t$, then use KP4 to show that $U_t(z, d)$ depends on $d$ only through $E_d[U_{t+1}]$, strictly increasingly, which defines $u_t$.
- Part 2: compare $\alpha u_t(z, a) + (1-\alpha) u_t(z, b)$ with $u_t(z, \alpha a + (1-\alpha) b)$, using that $I_{t+1}$ is convex because expectation is affine in the lottery.
- Part 3: show that the right-hand side defines a monotone, subhomogeneous operator on continuous functions $D \to C$ that is a contraction for the Thompson metric, apply Banach's fixed point theorem, and show that every positive continuous fixed point takes values in $C$.

## Sources

- David M. Kreps and Evan L. Porteus, "Temporal Resolution of Uncertainty and Dynamic Choice Theory", *Econometrica* 46(1):185–200, 1978, [doi:10.2307/1913656](https://doi.org/10.2307/1913656).
- Larry G. Epstein and Stanley E. Zin, "Substitution, Risk Aversion, and the Temporal Behavior of Consumption and Asset Returns: A Theoretical Framework", *Econometrica* 57(4):937–969, 1989, [doi:10.2307/1913778](https://doi.org/10.2307/1913778).
