# Cost cutoffs with Pareto productivity in the Melitz–Ottaviano model

In the [Melitz–Ottaviano model](melitz-ottaviano-model.md), suppose productivity $1/c$ is Pareto with lower bound $1/c_M$ and shape $k > 0$, that is $G(c) = (c/c_M)^k$ on $[0, c_M]$, and put $\phi = 2(k+1)(k+2) c_M^k f_E$.

**Theorem.**

1. In the closed economy, $c_{Di} = (\gamma\phi/L_i)^{1/(k+2)}$.
2. In an open economy of $N$ countries with symmetric trade costs $\tau_{ni} = \tau > 1$ for all $n \ne i$ (and $\tau_{ii} = 1$), the domestic and export cost cutoffs are

    $$c_{Di} = \Bigl\{\frac{\gamma\phi}{L_i\bigl[1 + (N - 1)\tau^{-k}\bigr]}\Bigr\}^{1/(k+2)}, \qquad c_{Xni} = \frac{c_{Dn}}{\tau}.$$

So larger markets have lower cutoffs (tougher competition, higher average productivity), and a multilateral reduction in $\tau$ lowers every domestic cutoff.


## Depends on

- [Melitz–Ottaviano model of heterogeneous firms with linear demand](melitz-ottaviano-model.md)

## Proof depends on

- [Firm outcomes are determined by the cost cutoff in the Melitz–Ottaviano model](firm-outcomes-given-the-cost-cutoff.md)
- [Change of variables in the Lebesgue integral on the line](../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md)
- [The Beta integral](../../../Probability/distributions/continuous/beta-laws-and-order-statistics/dirichlet-distribution/dirichlet-law/lintegral-ioo-rpow-mul-rpow.md)

## Sources

- M. J. Melitz and S. J. Redding, "Heterogeneous firms and trade", in G. Gopinath, E. Helpman and K. Rogoff (eds.), *Handbook of International Economics*, Vol. 4, Elsevier, 2014, pp. 1–54, <https://doi.org/10.1016/B978-0-444-54314-1.00001-X> (read in the authors' copy of the typeset chapter), Section 8 (the closed-economy cutoff with Pareto costs and the open-economy cutoffs (28), with the comparative statics after them; the chapter writes the number of countries as $M$).
- The model on this page is the survey chapter's restatement, not the original definitions of Melitz and Ottaviano (2008), whose published version was not read.
- M. J. Melitz and G. I. P. Ottaviano, "Market size, trade, and productivity", *Review of Economic Studies* 75(1):295–316, 2008, <https://doi.org/10.1111/j.1467-937X.2007.00463.x> (the original model)
