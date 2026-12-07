# A bank's choice between scale and liquidity

In the [maturity-mismatch model](bank-maturity-mismatch-model.md), take the crisis interest rate $R \in [\rho_0, 1]$ as given. The continuation scale in a crisis is

$$
j = \min\Bigl\{\frac{x}{1 - \rho_0/R},\ 1\Bigr\}\,i, \qquad i = \frac{A}{1 - \pi - \alpha\rho_0 + (1 - \alpha)x},
$$

and over liquidity ratios $x \in [0, 1 - \rho_0/R]$ the entrepreneur maximizes

$$
(\rho_1 - \rho_0)\bigl[\alpha i + (1 - \alpha) j\bigr] = (\rho_1 - \rho_0)\,\frac{\alpha + (1 - \alpha)\frac{x}{1 - \rho_0/R}}{1 - \pi - \alpha\rho_0 + (1 - \alpha)x}\,A.
$$

The entrepreneur takes the maximal short-term debt, $x = 0$, if and only if

$$
\alpha + \pi > 1 + \alpha\rho_0\Bigl(\frac1R - 1\Bigr),
$$

and otherwise takes just enough short-term debt to continue at full scale in a crisis, $x = 1 - \rho_0/R$, that is, $d = \pi - 1 + \rho_0/R$. Under $\alpha + \pi < 1$ the second case holds for every $R \in [\rho_0, 1]$, and a lower crisis rate $R$ lets the bank hold less liquidity and invest more.

## Depends on

- [Bank investment with a maturity mismatch](bank-maturity-mismatch-model.md)

## Proof depends on

No page of this wiki. Solving the refinancing and borrowing constraints gives $j$ and $i$; the objective is a ratio of affine functions of $x$, hence monotone on the interval of admissible liquidity ratios, so its maximum is at an endpoint, and comparing the endpoints gives the stated condition.

## Sources

- E. Farhi and J. Tirole, "Collective Moral Hazard, Maturity Mismatch, and Systemic Bailouts", *American Economic Review* 102(1):60–93, 2012, [doi:10.1257/aer.102.1.60](https://doi.org/10.1257/aer.102.1.60), Section I.A (the derivation before Assumption 2); locators refer to the authors’ manuscript of February 2011 marked as forthcoming in the journal.
