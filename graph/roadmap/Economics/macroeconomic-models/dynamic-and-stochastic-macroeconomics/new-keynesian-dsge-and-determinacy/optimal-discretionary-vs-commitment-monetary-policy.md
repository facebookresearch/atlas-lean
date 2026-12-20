# Optimal discretionary versus commitment monetary policy under cost-push shocks

In the linear-quadratic New Keynesian policy problem with persistent cost-push shocks not almost surely identically zero, discretionary optimization yields a static targeting rule with stabilization bias, whereas $t = 0$ optimal commitment strictly improves welfare through history-dependent price-level targeting.

In the [three-equation New Keynesian model](dynamic-is-curve-and-three-equation-nk-model.md) with $\beta \in (0, 1)$, $\kappa > 0$, output-gap welfare weight $\alpha > 0$, and stationary AR(1) cost-push shock $u_t = \rho u_{t-1} + \varepsilon_t$ ($\rho \in [0, 1)$, where $\{\varepsilon_t\}$ are i.i.d. mean-zero bounded innovations), the central bank minimizes

$$
L_0 = \frac{1}{2} \mathbb{E}_0 \sum_{t=0}^{\infty} \beta^t \bigl(\pi_t^2 + \alpha x_t^2\bigr)
$$

subject to the NKPC $\pi_t = \beta \mathbb{E}_t[\pi_{t+1}] + \kappa x_t + u_t$ for all $t \ge 0$.

**Theorem (Clarida–Galí–Gertler 1999).**

1. **Optimal discretion:** Taking future expectations $\mathbb{E}_t[\pi_{t+1}]$ as given each period, the unique Markov-perfect discretionary policy satisfies the static targeting rule $x_t = -(\kappa / \alpha) \pi_t$, yielding

    $$
    \pi_t^{\mathrm{disc}} = \frac{\alpha}{\alpha(1 - \beta \rho) + \kappa^2} u_t, \qquad x_t^{\mathrm{disc}} = -\frac{\kappa}{\alpha(1 - \beta \rho) + \kappa^2} u_t.
    $$

2. **Optimal commitment at $t = 0$:** Committing at $t = 0$ to state-contingent plans $\{(\pi_t, x_t)\}$ yields the first-order conditions $\alpha x_0 + \kappa \pi_0 = 0$ at $t = 0$ and, for every $t \ge 1$,

    $$
    x_t - x_{t-1} = -\frac{\kappa}{\alpha} \pi_t,
    $$

    which is history-dependent. Commitment achieves strictly lower expected loss than discretion ($L_0^{\mathrm{comm}} < L_0^{\mathrm{disc}}$) if and only if the cost-push process $\{u_t\}$ is not almost surely identically zero (i.e., $u_0 \neq 0$ or $\operatorname{Var}(\varepsilon_t) > 0$).

**Proof sketch.** Under discretion, period-$t$ minimization of $\frac{1}{2}(\pi_t^2 + \alpha x_t^2)$ subject to $\pi_t = \kappa x_t + \text{const}$ gives $\alpha x_t + \kappa \pi_t = 0$, and iterating forward yields part 1. Under $t = 0$ commitment, forming the Lagrangian with multipliers $\mu_t$ on $\pi_t - \beta \mathbb{E}_t[\pi_{t+1}] - \kappa x_t - u_t = 0$ yields $\pi_t + \mu_t - \mu_{t-1} = 0$ for all $t \ge 0$ (with $\mu_{-1} = 0$) and $\alpha x_t - \kappa \mu_t = 0$, giving $x_t - x_{t-1} = -(\kappa / \alpha) \pi_t$ for $t \ge 1$. Because the discretionary path is feasible under commitment but violates the commitment first-order condition whenever $x_{t-1} \neq 0$ for some $t \ge 1$, strict convexity of $L_0$ implies $L_0^{\mathrm{comm}} < L_0^{\mathrm{disc}}$.

## Depends on

- [Canonical three-equation New Keynesian DSGE system](dynamic-is-curve-and-three-equation-nk-model.md)

## Proof depends on

- [Canonical three-equation New Keynesian DSGE system](dynamic-is-curve-and-three-equation-nk-model.md)
- [Convex KKT conditions are sufficient](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/is-min-on-of-karush-kuhn-tucker-convex.md)

## Sources

- Richard Clarida, Jordi Galí, and Mark Gertler, "The Science of Monetary Policy: A New Keynesian Perspective", *Journal of Economic Literature* 37(4):1661–1707, 1999, [doi:10.1257/jel.37.4.1661](https://doi.org/10.1257/jel.37.4.1661), Section 3 (pp. 1669–1672) and Section 4.2.2 (Equations (4.17)–(4.19), p. 1681).
- Michael Woodford, *Interest and Prices: Foundations of a Theory of Monetary Policy*, Princeton University Press, 2003, [doi:10.2307/j.ctv30pnvmf](https://doi.org/10.2307/j.ctv30pnvmf), Chapter 7, Section 1.2 (pp. 475–485).
