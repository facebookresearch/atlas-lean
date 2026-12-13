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

## Depends on

- [Temporal lotteries and the recursive utility model](temporal-lotteries-and-recursive-utility-model.md)
- [Rational preference relation](../../preference-relations-and-choice/preference.md)

## Proof depends on

- [Herstein–Milnor mixture-space theorem](../../von-neumann-morgenstern-expected-utility-theorem/herstein-milnor-mixture-space-theorem.md)
- [Banach's fixed-point theorem: existence](../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md)
- [Banach's fixed-point theorem: uniqueness](../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-unique.md)

## Expansion

- Part 1: derive mixture continuity and $\tfrac12$-independence on $D_t$ from KP1–KP3 (Archimedean continuity and strict independence), apply the mixture-space theorem to each $\succsim_t$ on $D_t$ to get $U_t$, then use KP4 to show that $U_t(z, d)$ depends on $d$ only through $E_d[U_{t+1}]$, strictly increasingly, which defines $u_t$.
- Part 2: compare $\alpha u_t(z, a) + (1-\alpha) u_t(z, b)$ with $u_t(z, \alpha a + (1-\alpha) b)$, using that $I_{t+1}$ is convex because expectation is affine in the lottery.
- Part 3: show that the right-hand side defines a monotone, subhomogeneous operator on continuous functions $D \to C$ that is a contraction for the Thompson metric, apply Banach's fixed point theorem, and show that every positive continuous fixed point takes values in $C$.

## Sources

- David M. Kreps and Evan L. Porteus, "Temporal Resolution of Uncertainty and Dynamic Choice Theory", *Econometrica* 46(1):185–200, 1978, [doi:10.2307/1913656](https://doi.org/10.2307/1913656), Section 3 (temporal consistency and the recursive representation), Section 4 (the equivalent formulation on temporal lotteries) and Section 5 (preference for early or late resolution of uncertainty).
- Larry G. Epstein and Stanley E. Zin, "Substitution, Risk Aversion, and the Temporal Behavior of Consumption and Asset Returns: A Theoretical Framework", *Econometrica* 57(4):937–969, 1989, [doi:10.2307/1913778](https://doi.org/10.2307/1913778), Section 3 and the appendices (recursive utility functions and their existence).
