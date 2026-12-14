# Market equilibrium with loss-averse consumers

Consider the products $y_1, \dots, y_n$ on the circle and a consumer with the
[reference-dependent utility](reference-dependent-utility-of-a-salop-consumer.md) $U$, her taste $\chi$ having the uniform prior on $[0, 1]$, the circle of
circumference $1$. The consumer has a prior $H$, a probability distribution with finite mean on the nonnegative price
vectors $p \in \mathbb{R}_+^n$ she might face, so that $\Gamma_{\sigma, H}$ has finite first moments; she chooses which good to buy after observing the realized $\chi$ and the realized
price vector, by a *strategy* $\sigma \colon [0, 1] \times \mathbb{R}_+^n \to \{1, \dots, n\}$, which is assumed measurable. Her reference point is the
distribution $\Gamma_{\sigma, H}$ of the outcome

$$(k_1, k_2) = \bigl(v - t\,d(\chi, y_{\sigma(\chi, p)}),\; -p_{\sigma(\chi, p)}\bigr)$$

in product satisfaction and money that is induced by $\sigma$, by $H$ for the price vector $p$, and by the uniform prior
for $\chi$. The strategy $\sigma$ is a *personal equilibrium* for the price distribution $H$ if

$$\sigma(\chi, p) \in \operatorname*{argmax}_{i \in \{1, \dots, n\}} U\bigl((v - t\,d(\chi, y_i), -p_i) \bigm| \Gamma_{\sigma, H}\bigr)
\quad \text{for all } \chi \in [0, 1] \text{ and } p \in \mathbb{R}_+^n .$$

Firm $i$ produces good $y_i$. The firms' costs are jointly distributed according to $\Theta$ on
$\prod_{i = 1}^n [\underline c_i, \bar c_i]$, where $[\underline c_i, \bar c_i]$ is the smallest closed interval containing the
support of firm $i$'s cost distribution. Firm $i$'s *pricing function* is a measurable map
$P_i \colon [\underline c_i, \bar c_i] \to \mathbb{R}_+$; for $P = (P_1, \dots, P_n)$, $H_P$ is the market price distribution induced
by $P$ and $\Theta$, and $P_{-i}(c_{-i}) = (P_j(c_j))_{j \ne i}$. The profile $\{P, \sigma\}$ is a *market equilibrium* if

1. $\sigma$ is a personal equilibrium for the price distribution $H_P$, and
2. for each $i$ and each $c_i \in [\underline c_i, \bar c_i]$,

$$P_i(c_i) \in \operatorname*{argmax}_{p_i \in \mathbb{R}_+} (p_i - c_i)\,\Pr\bigl[\sigma\bigl(\chi, (p_i, P_{-i}(c_{-i}))\bigr) = i \bigm| c_i\bigr].$$

A market equilibrium is a *focal-price equilibrium* if there is a price $p^*$, the *focal price*, that all firms charge
with probability one. It is an *interior equilibrium* if, for any equilibrium price vector, all firms sell to a positive
measure of consumers on each side of their location.

## Depends on

- [Reference-dependent utility of a Salop consumer](reference-dependent-utility-of-a-salop-consumer.md)

## Proof depends on

None.

## Sources

- P. Heidhues and B. Kőszegi, "Competition and price variation when consumers are loss averse", *American Economic Review* 98(4):1245–1268, 2008, <https://doi.org/10.1257/aer.98.4.1245>, Section I.C: Definitions 1–4 and the timing of the market model (Figure 2), pp. 1251–1253. Four
  departures in notation and hypotheses: the source writes the consumer's strategy with its arguments in either order,
  and this page writes $\sigma(\chi, p)$ throughout; Definition 1 writes the money component of the outcome as $p_i$,
  and this page writes it as $-p_i$, consistent with the intrinsic utility $k_2 = -p$ of Section I.A; Definition 1
  quantifies over $p \in \mathbb{R}^n$, and this page over the nonnegative price vectors $p \in \mathbb{R}_+^n$ on which $\sigma$ and
  the prior $H$ are defined; and the source leaves implicit the measurability of $\sigma$ and of the $P_j$, which
  $\Gamma_{\sigma, H}$ and the probability in condition 2 require and which this page assumes.
