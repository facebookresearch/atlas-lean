# Efficient production economy with Hicks-neutral productivity

An economy has goods $i = 1, \dots, N$ and factors $f = 1, \dots, F$, with factor $f$ in fixed supply $l_f > 0$.

Here $N$ and $F$ are arbitrary natural numbers, including zero; the indices are represented by `Fin N` and `Fin F`. Physical quantities, production-function values, and aggregator values are nonnegative real numbers. Prices and wages are real numbers without additional sign restrictions.

- Good $i$ is produced by competitive firms with the production function $y_i = A_i F_i(l_{i1}, \dots, l_{iF}, x_{i1}, \dots, x_{iN})$, where $A_i > 0$ is Hicks-neutral technology, $F_i$ has constant returns to scale, $l_{if}$ is factor $f$ used by $i$, and $x_{ij}$ is good $j$ used by $i$. Constant returns means $F_i(t l_i, t x_i) = t F_i(l_i, x_i)$ for every nonnegative $t$ and every nonnegative input vector.
- Final demand is that of a representative household with a constant-returns aggregator $D$: aggregate output is $Y = D(c_1, \dots, c_N)$, maximized subject to $\sum_i p_i c_i = \sum_f w_f l_f + \sum_i \pi_i$, where $p_i$ are goods prices, $w_f$ factor wages and $\pi_i$ profits. Constant returns means $D(t c) = t D(c)$ for every nonnegative $t$ and every nonnegative consumption vector.
- Markets clear: $y_i = \sum_j x_{ji} + c_i$ and $l_f = \sum_i l_{if}$.

A competitive equilibrium is defined in the usual way, with all agents taking prices as given. Specifically, each firm chooses nonnegative factor and intermediate inputs to maximize $p_i A_i F_i(l_i,x_i) - \sum_f w_f l_{if} - \sum_j p_j x_{ij}$ at fixed prices and wages. Profits satisfy $\pi_i = p_i y_i - \sum_f w_f l_{if} - \sum_j p_j x_{ij}$. The household chooses nonnegative consumption to maximize $D(c)$ subject to the budget equality above.

Write $Y(A_1, \dots, A_N)$ for aggregate output of a supplied competitive-equilibrium selection,
defined exactly on technology vectors admitting a competitive equilibrium. Its value equals the
aggregate output of the selected allocation. Neither equilibrium existence for every positive
technology vector nor uniqueness is asserted. The steady-state technology vector is the all-ones
vector and admits a competitive equilibrium, so its selected output is defined. The _sales share_
(Domar weight) of producer $i$ is

$$\lambda_i = \frac{p_i y_i}{\sum_{j} p_j c_j},$$

the sales of $i$ as a fraction of nominal GDP. Division is total real division, so the expression equals zero when nominal final expenditure is zero; the interpretation as a fraction of nominal GDP applies when that expenditure is nonzero.

The efficient production economy is the type of all supplied economy data satisfying these defining
conditions. Each member supplies its fixed factor supplies, production functions, household
aggregator, equilibrium selection, output function, and steady-state technology vector. At each
admitted technology vector, the selected allocation maximises final demand over all nonnegative
allocations satisfying the production equations and the goods and factor balances.

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Section 2 (general framework). The locators on this card are to the revised working paper (NBER Working Paper 23145, revised September 2018), pp. 6–7, whose text was read; the published version's numbering was not checked.
