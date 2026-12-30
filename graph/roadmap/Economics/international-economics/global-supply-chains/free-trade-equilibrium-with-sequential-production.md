# Free trade equilibrium with sequential production

Consider countries $c \in \mathcal C = \{1, \dots, C\}$ with labor endowments $L_c > 0$, one factor (labor, inelastically supplied and immobile) and one final good produced in a continuum of stages $s \in \mathcal S = (0, S]$, $S > 0$. At each stage, one unit of the intermediate good of the previous stage and one unit of labor produce one unit of the next intermediate good, except that mistakes destroy units at a Poisson rate $\lambda_c > 0$, with $\lambda_c$ strictly decreasing in $c$: a firm of country $c$ that combines $q(s)$ units of intermediate good $s$ with $q(s)\,ds$ units of labor produces $q(s + ds) = (1 - \lambda_c \, ds) q(s)$ units of intermediate good $s + ds$, for infinitesimal $ds$. Markets are perfectly competitive and goods freely traded; $p(s)$ is the world price of intermediate good $s$, with intermediate good $0$ in infinite supply at price $p(0) = 0$ and the final good $S$ the numeraire, $p(S) = 1$. Every firm that produces an intermediate good $s + ds$ produces a set of stages of measure $\Delta > 0$ around it: there is $s_\Delta < s + ds \le s_\Delta + \Delta$ such that $q(s + ds) > 0$ implies $q(s') > 0$ for all $s' \in (s_\Delta, s_\Delta + \Delta]$.

A **free trade equilibrium** is a family of output levels $Q_c : \mathcal S \to \mathbb R_+$ and wages $w_c \in \mathbb R_+$ for $c \in \mathcal C$, and intermediate good prices $p : \mathcal S \to \mathbb R_+$, such that:

1. (zero profit) for every $c$, $p(s + ds) \le (1 + \lambda_c \, ds) p(s) + w_c \, ds$, with equality if $Q_c(s') > 0$ for all $s' \in (s, s + ds]$;
2. (goods market clearing) $\sum_c Q_c(s_2) - \sum_c Q_c(s_1)$ ${}= -\int_{s_1}^{s_2} \sum_c \lambda_c Q_c(s) \, ds$ for all $s_1 \le s_2$;
3. (labor market clearing) $\int_0^S Q_c(s) \, ds = L_c$ for every $c$.

Condition 1 is written, as in the source, with an infinitesimal $ds$: the unit cost of intermediate good $s + ds$ in country $c$ is $[p(s) + w_c \, ds]/(1 - \lambda_c \, ds)$.

## Expansion

Statement prerequisites:

No page: the statement is self-contained.

Proof prerequisites:

No page: a definition has no proof.

## Sources

- A. Costinot, J. Vogel and S. Wang, "An elementary theory of global supply chains", *Review of Economic Studies* 80(1):109–144, 2013, <https://doi.org/10.1093/restud/rds023>: Section 2 (environment, production function (1) and the measure-$\Delta$ assumption) and Section 3.1 (conditions (2)–(4) and Definition 1). (Read in the published version.)
