# Trading and intervention by multiple blockholders

A firm has one share. A risk-neutral manager owns $\alpha$ shares and each of $I \ge 1$ risk-neutral blockholders owns $\beta/I$ shares, with $\alpha + \beta < 1$. In the first stage the manager chooses an action $a \ge 0$ at personal cost $a$, and each blockholder $i$ chooses an action $b_i \ge 0$ at personal cost $b_i$; the manager's action is privately observed and the blockholders' actions are public. Firm value is

$$
\tilde v = \varphi_a\log(1 + a) + \varphi_b\log\Bigl(1 + \sum_i b_i\Bigr) + \tilde\eta, \qquad \tilde\eta \sim N(0, \sigma_\eta^2),
$$

with productivities $\varphi_a, \varphi_b > 0$ and $\sigma_\eta > 0$. In the second stage each blockholder observes $\tilde v$ and submits a market order $x_i$; noise traders submit $\tilde\epsilon \sim N(0, \sigma_\epsilon^2)$ with $\sigma_\epsilon > 0$, independent of $\tilde\eta$; and a competitive market maker who observes the total order flow $\tilde y = \sum_i x_i + \tilde\epsilon$ sets the price $\tilde p$ equal to the expected firm value given $\tilde y$. The manager maximizes the market value of his shares less his cost, $\mathbb{E}[\alpha\tilde p - a]$; each blockholder maximizes her trading profit plus the fundamental value of her shares less her cost. Price informativeness is $\mathbb{E}[d\tilde p/d\tilde v]$. Parameters are restricted so that the equilibrium actions are strictly positive.

## Depends on

No page of this wiki. The definition uses only standard objects: normal distributions, independence and conditional expectation.

## Proof depends on

None: this page is a definition and has no proof.

## Sources

- A. Edmans and G. Manso, "Governance Through Trading and Intervention: A Theory of Multiple Blockholders", *Review of Financial Studies* 24(7):2395–2428, 2011, [doi:10.1093/rfs/hhq145](https://doi.org/10.1093/rfs/hhq145), Section 2 (equation (1), ownership, the trading stage and the objectives) and Appendix A (the restrictions making actions positive); locators refer to the authors’ manuscript marked as forthcoming in the journal.
