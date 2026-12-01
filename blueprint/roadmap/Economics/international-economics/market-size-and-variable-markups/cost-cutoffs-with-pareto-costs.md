# Cost cutoffs with Pareto productivity in the Melitz–Ottaviano model

In the [Melitz–Ottaviano model](melitz-ottaviano-model.md), suppose productivity $1/c$ is Pareto with lower bound $1/c_M$ and shape $k > 0$, that is $G(c) = (c/c_M)^k$ on $[0, c_M]$, and put $\phi = 2(k+1)(k+2) c_M^k f_E$.

**Theorem.**

1. In the closed economy, $c_{Di} = (\gamma\phi/L_i)^{1/(k+2)}$.
2. In an open economy of $N$ countries with symmetric trade costs $\tau_{ni} = \tau > 1$ for all $n \ne i$ (and $\tau_{ii} = 1$), the domestic and export cost cutoffs are

    $$c_{Di} = \Bigl\{\frac{\gamma\phi}{L_i\bigl[1 + (N - 1)\tau^{-k}\bigr]}\Bigr\}^{1/(k+2)}, \qquad c_{Xni} = \frac{c_{Dn}}{\tau}.$$

So larger markets have lower cutoffs (tougher competition, higher average productivity), and a multilateral reduction in $\tau$ lowers every domestic cutoff.

**Proof.** A firm of country $i$ with cost $c$ sells in market $n$ exactly when $\tau_{ni}c \le c_{Dn}$ (the choke price there), earning $\frac{L_n}{4\gamma}(c_{Dn} - \tau_{ni}c)^2$ by the [firm outcomes](firm-outcomes-given-the-cost-cutoff.md) with delivered cost $\tau_{ni}c$. With $G(c) = (c/c_M)^k$ and the substitution $c = c_{Dn}t/\tau_{ni}$,

$$\int_0^{c_{Dn}/\tau_{ni}} (c_{Dn} - \tau_{ni}c)^2 \, dG(c) = \frac{k\,c_{Dn}^{k+2}}{\tau_{ni}^k c_M^k} \int_0^1 (1 - t)^2 t^{k-1} \, dt = \frac{2\,c_{Dn}^{k+2}}{(k+1)(k+2)\,\tau_{ni}^k c_M^k},$$

using the Beta integral $B(k, 3) = 2/(k(k+1)(k+2))$. Free entry, expected profit equal to $f_E$, therefore reads $\sum_n L_n \tau_{ni}^{-k} c_{Dn}^{k+2} = \gamma\phi$ for every $i$ (with $\tau_{ii} = 1$). In autarky this is part 1. With $\tau_{ni} = \tau$ for $n \ne i$, put $x_n = L_n c_{Dn}^{k+2}$: the system is $Tx = \gamma\phi\mathbf 1$ with $T = (1 - \tau^{-k})I + \tau^{-k}\mathbf 1\mathbf 1^{\top}$, whose eigenvalues $1 - \tau^{-k}$ and $1 + (N-1)\tau^{-k}$ are positive as $\tau > 1$, so its unique solution is $x_n = \gamma\phi/(1 + (N - 1)\tau^{-k})$. The export cutoff $c_{Xni} = c_{Dn}/\tau$ is the selling condition above.

## Depends on

- [Melitz–Ottaviano model of heterogeneous firms with linear demand](melitz-ottaviano-model.md)

## Proof depends on

- [Firm outcomes are determined by the cost cutoff in the Melitz–Ottaviano model](firm-outcomes-given-the-cost-cutoff.md)
- [Change of variables in the Lebesgue integral on the line](../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md)
- [The Beta integral](../../../Probability/distributions/continuous/dirichlet-distribution/dirichlet-law/lintegral-ioo-rpow-mul-rpow.md)

## Sources

- M. J. Melitz and S. J. Redding, "Heterogeneous firms and trade", in G. Gopinath, E. Helpman and K. Rogoff (eds.), *Handbook of International Economics*, Vol. 4, Elsevier, 2014, pp. 1–54, <https://doi.org/10.1016/B978-0-444-54314-1.00001-X> (read in the authors' copy of the typeset chapter), Section 8 (the closed-economy cutoff with Pareto costs and the open-economy cutoffs (28), with the comparative statics after them; the chapter writes the number of countries as $M$).
- The model on this page is the survey chapter's restatement, not the original definitions of Melitz and Ottaviano (2008), whose published version was not read.
- M. J. Melitz and G. I. P. Ottaviano, "Market size, trade, and productivity", *Review of Economic Studies* 75(1):295–316, 2008, <https://doi.org/10.1111/j.1467-937X.2007.00463.x> (the original model)
