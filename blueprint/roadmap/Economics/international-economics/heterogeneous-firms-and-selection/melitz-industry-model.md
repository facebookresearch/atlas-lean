# Industry equilibrium with heterogeneous firms (Melitz model)

Consider one monopolistically competitive sector whose composite input has unit cost `$w > 0$` and on which consumers spend `$X > 0$`. Varieties enter a CES aggregate with elasticity of substitution `$\sigma > 1$`, so a variety priced `$p$` faces demand `$q = A p^{-\sigma}$`, where `$A = X P^{\sigma-1}$` and `$P > 0$` is the CES price index; each firm, of measure zero, takes `$A$` as given.

- A firm with productivity `$\varphi > 0$` needs `$l = f + q/\varphi$` units of the input to produce `$q$` units, with fixed cost `$f > 0$`. It charges `$p(\varphi) = \frac{\sigma}{\sigma - 1}\frac{w}{\varphi}$` and earns profit `$\pi(\varphi) = B\varphi^{\sigma - 1} - wf$`, where `$B = \frac{(\sigma - 1)^{\sigma - 1}}{\sigma^{\sigma}} w^{1-\sigma} A$`. At the charged price and the demanded quantity, profit equals revenue minus input cost.
- A competitive fringe of potential entrants may pay a sunk cost of `$f_E > 0$` units of the input; an entrant then draws its productivity from a distribution `$G$` with a density `$g$` on `$(0, \infty)$`, with `$\int_0^\infty \varphi^{\sigma-1} \, dG(\varphi) < \infty$`, and produces if and only if its profit is nonnegative.
- The **survival cutoff** `$\varphi^* > 0$` satisfies the zero-profit condition `$B(\varphi^*)^{\sigma - 1} = wf$`, and **free entry** equates expected profit with the entry cost:

$$\int_{\varphi^*}^\infty \bigl[B\varphi^{\sigma - 1} - wf\bigr] \, dG(\varphi) = w f_E.$$

The CES price index satisfies `$P^{1-\sigma} = M_E \int_{\varphi^*}^\infty p(\varphi)^{1-\sigma} \, dG(\varphi)$`.

- With `$M_E \ge 0$` entrants, `$M = [1 - G(\varphi^*)] M_E$` firms are active, where `$G(\varphi^*)$` is the probability that an entrant draws productivity below `$\varphi^*$`; the sector's input supply `$L$` covers production and entry, `$L = (R - \Pi)/w + M_E f_E$`, where `$R$` and `$\Pi$` are aggregate revenue and profit, `$R = M_E \int_{\varphi^*}^\infty r(\varphi) \, dG(\varphi)$` with `$r(\varphi) = p(\varphi)q(\varphi)$` and `$\Pi = M_E \int_{\varphi^*}^\infty \pi(\varphi) \, dG(\varphi)$`, and `$R = X$`.

## Expansion

Statement prerequisites:

No page: the statement is self-contained.

Proof prerequisites:

No page: a definition has no proof.

## Sources

- M. J. Melitz and S. J. Redding, "Heterogeneous firms and trade", in G. Gopinath, E. Helpman and K. Rogoff (eds.), *Handbook of International Economics*, Vol. 4, Elsevier, 2014, pp. 1–54, <https://doi.org/10.1016/B978-0-444-54314-1.00001-X> (read in the authors' copy of the typeset chapter): Section 3 (preferences (1)–(2), technology, firm behavior, entry and exit with the zero-profit condition (3) and free entry (4)) and Section 4.1 (the mass of active firms and factor-market clearing). The finiteness of $\int \varphi^{\sigma-1} dG$ is the condition under which the chapter's limit $J(\varphi^*) \to 0$ as $\varphi^* \to \infty$ holds.
- The model on this page is the survey chapter's restatement, not the original definitions of Melitz (2003), whose published version was not read.
- M. J. Melitz, "The impact of trade on intra-industry reallocations and aggregate industry productivity", *Econometrica* 71(6):1695–1725, 2003, <https://doi.org/10.1111/1468-0262.00467> (the original model)
