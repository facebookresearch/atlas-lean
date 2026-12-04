# Selection into exporting in the symmetric open Melitz model

Consider $N \ge 2$ countries, each with one sector as in the [industry equilibrium with heterogeneous firms](melitz-industry-model.md) and a costlessly traded homogeneous numeraire good, produced in every country, so that all wages equal $1$. Trade and production costs are symmetric: a firm pays a fixed cost $f$ to serve its domestic market and $f_X$ to serve each foreign market (both in source-country labor), faces an iceberg cost $\tau \ge 1$ on exports (and $1$ domestically), and all countries share $f_E$ and $G$. A firm serving a market with market demand $B$ earns $B\varphi^{\sigma-1} - f$ at home and $B\tau^{1-\sigma}\varphi^{\sigma-1} - f_X$ in each foreign market, and serves a market if and only if that profit is nonnegative.

**Theorem.** In this symmetric setting there is exactly one equilibrium in which all countries have the same market demand $B$; in it all countries have a common domestic cutoff $\varphi^*$ and a common export cutoff $\varphi^*_X$, which satisfy

$$B(\varphi^*)^{\sigma-1} = f, \qquad B\tau^{1-\sigma}(\varphi^*_X)^{\sigma-1} = f_X, \qquad f J(\varphi^*) + f_X (N - 1) J(\varphi^*_X) = f_E,$$

with $J$ as for the [survival cutoff](unique-survival-cutoff.md). Hence $\varphi^*_X = \tau (f_X/f)^{1/(\sigma-1)} \varphi^*$, so that only the more productive firms export ($\varphi^*_X > \varphi^*$) exactly when $\tau^{\sigma-1} f_X > f$; and since $\tau$ does not enter the free-entry condition, a change in $\tau$ moves $\varphi^*$ and $\varphi^*_X$ in opposite directions.

**Proof.** With a common market demand $B$, the zero-profit conditions give $B = f(\varphi^*)^{1-\sigma}$ and $B\tau^{1-\sigma} = f_X(\varphi_X^*)^{1-\sigma}$, and substituting them into free entry, $\int [\pi_D(\varphi)^+ + (N-1)\pi_X(\varphi)^+] \, dG(\varphi) = f_E$, gives $fJ(\varphi^*) + f_X(N-1)J(\varphi_X^*) = f_E$; dividing the zero-profit conditions gives $\varphi_X^* = \tau(f_X/f)^{1/(\sigma-1)}\varphi^*$. As a function of $B$, the left side of the free-entry condition, $fJ((f/B)^{1/(\sigma-1)}) + f_X(N-1)J(\tau(f_X/B)^{1/(\sigma-1)})$, is continuous and strictly increasing on the values of $B$ where it is positive, tends to $0$ as $B \to 0$ and to $\infty$ as $B \to \infty$, by the properties of $J$ on the [survival-cutoff page](unique-survival-cutoff.md); so exactly one $B$ satisfies it. If $\tau$ rises, $\varphi_X^*$ rises for a given $\varphi^*$, so $J(\varphi_X^*)$ falls, and since $J$ is decreasing and $\tau$ does not enter the free-entry condition, $\varphi^*$ must fall; a fall in $\tau$ has the opposite effects.

## Depends on

- [Industry equilibrium with heterogeneous firms (Melitz model)](melitz-industry-model.md)
- [Unique survival cutoff in the Melitz model](unique-survival-cutoff.md)

## Proof depends on

- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)

## Sources

- M. J. Melitz and S. J. Redding, "Heterogeneous firms and trade", in G. Gopinath, E. Helpman and K. Rogoff (eds.), *Handbook of International Economics*, Vol. 4, Elsevier, 2014, pp. 1–54, <https://doi.org/10.1016/B978-0-444-54314-1.00001-X> (read in the authors' copy of the typeset chapter): Section 5 (the open economy with fixed and variable trade costs, the cutoff conditions (6) and free entry (7)–(8)) and Section 5.5 (the symmetric case, conditions (14)–(16), the ratio of the cutoffs and the selection condition; the chapter states that symmetry yields a common market demand, and the page states the symmetric equilibrium only).
- The model on this page is the survey chapter's restatement (the homogeneous outside good, in particular, belongs to the chapter's setup), not the original definitions of Melitz (2003), whose published version was not read.
- M. J. Melitz, "The impact of trade on intra-industry reallocations and aggregate industry productivity", *Econometrica* 71(6):1695–1725, 2003, <https://doi.org/10.1111/1468-0262.00467> (the original model)
