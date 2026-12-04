# Economy with entrepreneurial selection and credit constraints

Risk-neutral agents live two periods and discount at rate $r$. Each generation has a mass $1/2$ of capitalists owning production sites
and a mass $(N + 1)/2$ of workers, so each firm has one entrepreneur and $N$ production workers; a worker is a high-skill entrepreneur with probability $\lambda$ (innovation ability
$\gamma > 0$) and low-skill otherwise (ability $0$), skill being revealed after one period as entrepreneur. Final output is

$$y_t = \frac1\alpha N_t^{1-\alpha}\int_0^1 A_t(\nu)^{1-\alpha}x_t(\nu)^\alpha d\nu ;$$

each intermediate is made by a monopolist from one unit of the final good per unit and sold at
the limit price $\chi \in (1, 1/\alpha]$ (the cost of a competitive fringe that needs $\chi$ units). The inverse demand from final-good producers is
$p = (A_t(\nu)N/x)^{1-\alpha}$, so $p = \chi$ gives $x_t(\nu) = \chi^{-1/(1-\alpha)}A_t(\nu)N$ and profits
$\pi_t(\nu) = (\chi - 1)x_t(\nu) = \delta A_t(\nu)N$ with $\delta = (\chi - 1)\chi^{-1/(1-\alpha)}$. Sector productivity is
$A_t(\nu) = s_t(\nu)[\eta\bar A_{t-1} + \gamma_t(\nu)A_{t-1}]$, where $\gamma_t(\nu) \in \{0, \gamma\}$ is the ability of the entrepreneur running sector $\nu$, with project size $s \in \{\sigma, 1\}$, $\sigma < 1$, adoption parameter $\eta$, the
world frontier $\bar A_t = \bar A_0(1+g)^t$ and $\lambda\gamma < 1$; projects cost $\phi\kappa\bar A_{t-1}$ (small) or $\kappa\bar A_{t-1}$ (large), $\phi \in (0, 1)$.
An entrepreneur can divert a fraction $\mu$ of returns, so incentive compatibility requires paying at least $\mu\pi$; young
entrepreneurs have no funds, while old ones can invest their retained earnings. Capitalists choose project size and
whether to retain a low-skill old entrepreneur or hire a young one. The parameters satisfy Assumption 1,
$\delta_H < \kappa/[\sigma\mu\eta N(1+r)/(1+g)]$, where

$$\delta_L = \frac{\kappa}{N}\,\frac{1}{(1-\mu)(1-\sigma)\eta + \frac{1+r}{1+g}\mu\sigma\eta},\qquad \delta_H = \frac{\kappa}{N}\,\frac{1-\phi}{(1-\mu)(1-\sigma)(\eta + \lambda\gamma)} .$$

The state is proximity to the frontier $a_t = A_t/\bar A_t$, with $A_t = \int_0^1 A_t(\nu)d\nu$. Strategies with $R_t = 1$ (low-skill
entrepreneurs retained) are *investment-based*, those with $R_t = 0$ *innovation-based*.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Acemoglu, P. Aghion and F. Zilibotti, "Distance to frontier, selection, and economic growth", *Journal of the European Economic Association* 4(1):37–74, 2006, <https://doi.org/10.1162/jeea.2006.4.1.37>, Sections 3.1–4.2: equations (1)–(16), Lemma 1 and Assumption 1.
