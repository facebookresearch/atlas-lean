# Ohnsorge–Trefler model of trade with two-attribute heterogeneous workers

Each worker brings two attributes, $H$ and $L$, to the workplace, and a worker of type $(H, L)$ employed in industry $i \in [0, 1]$ performs the task level $T(H, L, i)$; employers cannot unbundle the attributes, and an industry's output is the sum of the tasks performed by its workers.

- **Technology.** $T$ is twice differentiable, increasing in $H$ and in $L$, and has constant returns to scale in $(H, L)$; there are no factor intensity reversals, and industries are ordered so that larger $i$ is more $H$-intensive.
- **Earnings.** With producer prices $P(i)$, a type-$(H, L)$ worker in industry $i$ earns $W(H, L, i) = P(i)T(H/L, 1, i)L$. In logs, with $s = \ln(H/L)$, $l = \ln L$, $p(i) = \ln P(i)$ and $t(s, i) = \ln T(H/L, 1, i)$, log earnings are $w(s, l, i) = p(i) + t(s, i) + l$, and $t_s > 0$.
- **Sorting.** A type-$(s, l)$ worker chooses an industry $i(s)$ that maximizes $w(s, l, i)$; the choice depends on $s$ (comparative advantage) and not on $l$ (absolute advantage).
- **Endowments.** The distribution of worker types $(s, l)$ is a distribution function $F_{sl}$ with density $f_{sl}$. For many results the source assumes $(s, l)$ bivariate normal with means $(\mu, 0)$, standard deviations $\sigma_s, \sigma_l$ and correlation $\rho$.
- **Output and equilibrium.** With a continuum of industries, output is measured per unit of $s$: the output of industry $i = i(s)$ is $Y(i) = \int_{-\infty}^{\infty}e^{t(s, i) + l}f_{sl}(s, l)\,dl$, the tasks performed by the workers of type $s$, who all choose $i(s)$. Product markets are perfectly competitive and clear internationally with no trade barriers, so all countries face the same prices $p(i)$, which equate industry supplies with industry demands and balance trade.

## Expansion

Statement prerequisites:

No page: the statement is self-contained.

Proof prerequisites:

No page: a definition has no proof.

## Sources

- F. Ohnsorge and D. Trefler, "Sorting it out: international trade with heterogeneous workers", *Journal of Political Economy* 115(5):868–892, 2007, <https://doi.org/10.1086/523657>: Section II (the task function, earnings, log-linearization (1)–(2), industry ordering, footnote 3), Section III (endowments and normality (3)) and Section V (industry output (6) and the definition of equilibrium). (Read in the published version.)
