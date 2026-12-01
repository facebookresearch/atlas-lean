
# Static equilibrium of the task-based model

In the [task-based production model](task-based-production-with-automation-and-new-tasks.md), suppose $\eta \to 0$ or $\zeta = 1$, so that factor demands are homothetic, and let $\hat\sigma = \sigma(1 - \eta) + \zeta\eta$ and $B = \tilde B^{\frac{\sigma - 1}{\hat\sigma - 1}}$. The conditions below are those of the source's definition, which it states after deriving task prices and factor demands from competitive cost minimization (its equations (5)–(7)); here they are the defining conditions.

Given $N$, $I \in (N - 1, N]$ and $K$, a *static equilibrium* is a set of factor prices $W, R$, thresholds $\tilde I, I^*$, employment $L$ and output $Y$ such that:
- $\tilde I$ satisfies $W/R = \gamma(\tilde I)$ and $I^* = \min\{I, \tilde I\}$;
- capital and labor markets clear: $B^{\hat\sigma - 1}(1 - \eta)\, Y\, (I^* - N + 1)\, R^{-\hat\sigma} = K$ and $B^{\hat\sigma - 1}(1 - \eta)\, Y \int_{I^*}^{N} \frac{1}{\gamma(i)}\bigl(\frac{W}{\gamma(i)}\bigr)^{-\hat\sigma} di = L$;
- factor prices satisfy the ideal price index condition $(I^* - N + 1)R^{1 - \hat\sigma} + \int_{I^*}^{N}\bigl(\frac{W}{\gamma(i)}\bigr)^{1 - \hat\sigma} di = B^{1 - \hat\sigma}$;
- labor supply satisfies $\nu'(L) = W/C$ with $C = RK + WL$, equivalently $L = L^s\bigl(W/(RK)\bigr)$ for an increasing function $L^s$.

The source restricts attention to capital stocks below the level at which $R = W/\gamma(N)$ (its Assumption 3), so that newly created tasks are produced with labor at once, as the model's timing presumes.

## Depends on

- [Task-based production with automation and new tasks](task-based-production-with-automation-and-new-tasks.md)

## Proof depends on

None: this page is a definition and states no result to prove.

## Sources
- D. Acemoglu and P. Restrepo, "The race between man and machine: implications of technology for growth, factor shares, and employment", *American Economic Review* 108(6):1488–1542, 2018, <https://doi.org/10.1257/aer.20160696>: Section I.B (Assumptions 2 and 3, task prices (5), the threshold (6), factor demands (7) and the definition of a static equilibrium with (8)–(11)).
