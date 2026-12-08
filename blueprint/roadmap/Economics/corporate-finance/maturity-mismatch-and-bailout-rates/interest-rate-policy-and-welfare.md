# Interest-rate policy in the maturity-mismatch economy

In the [maturity-mismatch model](bank-maturity-mismatch-model.md), a central bank sets the date-$1$ crisis interest rate $R \in [\rho_0, 1]$; the interest rate is $1$ otherwise. A rate $R \neq 1$ causes a deadweight loss $L(R) \ge 0$ with $L(1) = L'(1) = 0$ and $L$ decreasing on $[\rho_0, 1]$. If banks invest $i$ and can continue at scale $j$ in a crisis, date-$1$ consumer welfare is $V = -L(R) - (1 - R)\rho_0 j/R$ in a crisis and $V = 0$ otherwise, and the central bank's date-$1$ objective is $W = V + \beta j$ for a weight $\beta$ ($j = i$ without a crisis); its date-$0$ objective is the expectation of $W$. Banks choose their scale and liquidity as in the [bank's choice between scale and liquidity](bank-liquidity-choice.md), so when they anticipate the crisis rate $R$ they invest

$$
i(R) = \frac{A}{1 - \pi - \alpha\rho_0 + (1 - \alpha)(1 - \rho_0/R)}
$$

and hold liquidity ratio $x = 1 - \rho_0/R$.

Under commitment the central bank chooses $R$ at date $0$ to maximize $W^{\text{ex ante}}(R) = \bigl[\beta - (1 - \alpha)\tfrac{1 - R}{R}\rho_0\bigr] i(R) - (1 - \alpha)L(R)$. Without commitment, agents anticipate a crisis rate $R^* \in [\rho_0, 1]$, banks invest $i(R^*)$ with liquidity ratio $1 - \rho_0/R^*$, and in a crisis the central bank chooses $R \in [R^*, 1]$ to maximize

$$
W^{\text{ex post}}(R; R^*) = -L(R) + \Bigl[\beta - (1 - R)\frac{\rho_0}{R}\Bigr]\frac{1 - \rho_0/R^*}{1 - \rho_0/R}\,i(R^*),
$$

with argmax correspondence $\mathcal R(R^*)$. A no-commitment equilibrium rate is an $R^{nc}$ with $R^{nc} \in \mathcal R(R^{nc})$.

## Depends on

- [Bank investment with a maturity mismatch](bank-maturity-mismatch-model.md)
- [A bank's choice between scale and liquidity](bank-liquidity-choice.md)

## Proof depends on

None: this page is a definition and has no proof.

## Sources

- E. Farhi and J. Tirole, "Collective Moral Hazard, Maturity Mismatch, and Systemic Bailouts", *American Economic Review* 102(1):60–93, 2012, [doi:10.1257/aer.102.1.60](https://doi.org/10.1257/aer.102.1.60), Sections I.B–I.C (Assumptions 3–5), Section II and Section III (equations (1)–(3)); locators refer to the authors’ manuscript of February 2011 marked as forthcoming in the journal.
