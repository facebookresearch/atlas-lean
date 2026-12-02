# Coexistence of stable symmetric and core–periphery steady states

In [Krugman's core–periphery model](krugman-core-periphery-model.md), with the no-black-hole condition $\theta < 1$ and $\phi^{\mathrm{sust}} < \phi^{\mathrm{break}}$ as in [sustain and break sets](sustain-and-break-sets.md), use the sign definitions of stability of [break and sustain points](break-and-sustain-points.md) for $\lambda = 1/2$. For the corners, which are always steady states under $\dot\lambda = \gamma\lambda(1 - \lambda)(v_1 - v_2)$, call $\lambda = 0$ *stable* if $v_1 - v_2 < 0$ on some $(0, \varepsilon)$ and *unstable* if $v_1 - v_2 > 0$ there; call $\lambda = 1$ *stable* if $v_1 - v_2 > 0$ on some $(1 - \varepsilon, 1)$ and *unstable* if $v_1 - v_2 < 0$ there. *(These definitions are this page's.)*

**Theorem.**

1. If $\phi > \phi^{\mathrm{sust}}$, both core–periphery steady states $\lambda = 0$ and $\lambda = 1$ are stable; if $\phi < \phi^{\mathrm{sust}}$, both are unstable.
2. *(Derived.)* For every $\phi$ with $\phi^{\mathrm{sust}} < \phi < \phi^{\mathrm{break}}$, a nonempty range, the symmetric steady state and both core–periphery steady states are all stable.

**Proof.** (1) If $\phi > \phi^{\mathrm{sust}}$, part 1 of [sustain and break sets](sustain-and-break-sets.md) gives $v_1 < v_2$ at $\lambda = 0$. By the [instantaneous-equilibrium page](instantaneous-equilibrium-exists-uniquely.md), $w_j$ and $G_j$ are continuous and positive on $[0, 1]$, hence so is $v_j = w_jG_j^{-\mu}$. So $v_1 - v_2 < 0$ on some $[0, \varepsilon)$. If $\phi < \phi^{\mathrm{sust}}$, then $v_1 > v_2$ at $\lambda = 0$, and the same argument gives the opposite sign. For $\lambda = 1$: exchanging the labels of the regions maps the unique solution at $\lambda$ to the unique solution at $1 - \lambda$ and changes the sign of $v_1 - v_2$ ([the symmetric steady state](symmetric-steady-state.md), part 2).

(2) The range is nonempty by part 3 of [sustain and break sets](sustain-and-break-sets.md). The corners are stable by (1), and the symmetric steady state is stable by part 2 of [break and sustain points](break-and-sustain-points.md), since $\phi < \phi^{\mathrm{break}}$.

## Depends on

- [Krugman's core–periphery model](krugman-core-periphery-model.md)
- [Sustain and break sets, and the sustain point comes first](sustain-and-break-sets.md)

## Proof depends on

- [Sustain and break sets, and the sustain point comes first](sustain-and-break-sets.md)
- [Break and sustain points of the core–periphery model](break-and-sustain-points.md)
- [Existence, uniqueness and continuity of the instantaneous equilibrium](instantaneous-equilibrium-exists-uniquely.md)
- [The symmetric steady state of the core–periphery model](symmetric-steady-state.md)

## Sources

- F. Robert-Nicoud, "The structure of simple ‘New Economic Geography’ models (or, On identical twins)", *Journal of Economic Geography* 5(2):201–234, 2005, <https://doi.org/10.1093/jnlecg/lbh037>: Section 4.1, pp. 219–220 ("there even exists a region of the parameter space for which the symmetric and agglomeration equilibria are all three stable"), Figure 3 and its discussion, pp. 220–221 ("For intermediate values of $\phi$, both the dispersed and the core-periphery outcomes are stable because $\phi^{\mathrm{sust}} < \phi^{\mathrm{break}}$"), and "The corner steady-states are stable whenever $\phi \ge \phi^{\mathrm{sust}}$", p. 222. **Derived:** stability is defined by sign patterns of $v_1 - v_2$; the page states strict inequalities and leaves the endpoint cases open. The source's narrative of path dependence and policy reversal (pp. 221, 228) is not stated. Read in the published version.
