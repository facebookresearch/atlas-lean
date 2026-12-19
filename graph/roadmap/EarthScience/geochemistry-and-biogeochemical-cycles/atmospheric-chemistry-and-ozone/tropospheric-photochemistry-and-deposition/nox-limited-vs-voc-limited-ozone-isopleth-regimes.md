# NOx-limited and VOC-limited tropospheric ozone production regimes

In a steady radical budget with fixed radical production $P_{\mathrm{HOx}}$, ozone production is the unique positive root of an exact budget; in two joint asymptotic regimes it approaches a $\mathrm{NO_x}$-limited expression linear in $[\mathrm{NO}]$ and a VOC-limited expression proportional to $[\mathrm{VOC}]/[\mathrm{NO_2}]$, each under stated small-parameter conditions.

**Setting.** Lump $\mathrm{HO_2}$ and organic peroxy radicals together as $\mathrm{HO_2}$ and consider the steady-state radical system

$$
\begin{aligned}
&\text{primary production of } \mathrm{OH} \text{ and } \mathrm{HO_2} \text{ at total rate } P_{\mathrm{HOx}} > 0, \text{ of which } P_{\mathrm{OH}} \in [0, P_{\mathrm{HOx}}] \text{ as OH}, \\
&\mathrm{OH} + \mathrm{VOC} \ (+\,\mathrm{O_2}) \xrightarrow{k_V} \mathrm{HO_2} + \text{products}, \qquad \mathrm{HO_2} + \mathrm{NO} \xrightarrow{k_2} \mathrm{OH} + \mathrm{NO_2}, \\
&\mathrm{HO_2} + \mathrm{HO_2} \xrightarrow{k_H} \mathrm{H_2O_2} + \mathrm{O_2}, \qquad \mathrm{OH} + \mathrm{NO_2} \ (+\,M) \xrightarrow{k_N} \mathrm{HNO_3},
\end{aligned}
$$

with all coefficients positive and $[\mathrm{VOC}], [\mathrm{NO}], [\mathrm{NO_2}] > 0$ given. Write $A = k_V[\mathrm{VOC}]$, $B = k_N[\mathrm{NO_2}]$ and $C = k_2[\mathrm{NO}]$. Each $\mathrm{HO_2} + \mathrm{NO}$ reaction yields one $\mathrm{NO_2}$, whose photolysis yields one ozone molecule, so ozone production is $P = P(\mathrm{O_3}) = C[\mathrm{HO_2}]$. Assume steady state of OH and $\mathrm{HO_2}$:

$$
(A + B)[\mathrm{OH}] = C[\mathrm{HO_2}] + P_{\mathrm{OH}}, \qquad P_{\mathrm{HOx}} = 2k_H[\mathrm{HO_2}]^2 + B[\mathrm{OH}].
$$

**Theorem.**

(1) *Exact budget.* $P$ is the unique positive root of

$$
P_{\mathrm{HOx}} = 2k_H\frac{P^2}{C^2} + \frac{B\,(P + P_{\mathrm{OH}})}{A + B}.
$$

(2) *$\mathrm{NO_x}$-limited regime.* Along any family of parameters in which the nitric acid share of termination $B[\mathrm{OH}]/P_{\mathrm{HOx}} \to 0$, the ratio of $P$ to $C\sqrt{P_{\mathrm{HOx}}/(2k_H)}$ tends to $1$.

(3) *VOC-limited regime.* Along any family in which, jointly, the peroxide share $2k_H[\mathrm{HO_2}]^2/P_{\mathrm{HOx}} \to 0$, the ratio $B/A \to 0$ and the ratio $P_{\mathrm{OH}}/P \to 0$, the ratio of $P$ to $AP_{\mathrm{HOx}}/B$ tends to $1$.

*Proof.* (1) The OH balance gives $[\mathrm{OH}] = (P + P_{\mathrm{OH}})/(A + B)$ and $[\mathrm{HO_2}] = P/C$; substituting into the radical balance gives the equation. Its right side is strictly increasing in $P \ge 0$, equals $BP_{\mathrm{OH}}/(A + B) < P_{\mathrm{HOx}}$ at $P = 0$ and tends to infinity, so it has exactly one positive root. (2) The radical balance gives $2k_H(P/C)^2 = P_{\mathrm{HOx}}(1 - B[\mathrm{OH}]/P_{\mathrm{HOx}})$, so $P/(C\sqrt{P_{\mathrm{HOx}}/(2k_H)}) = \sqrt{1 - B[\mathrm{OH}]/P_{\mathrm{HOx}}} \to 1$. (3) The radical balance gives $B[\mathrm{OH}] = P_{\mathrm{HOx}}(1 - \delta)$ with $\delta = 2k_H[\mathrm{HO_2}]^2/P_{\mathrm{HOx}}$, and the OH balance gives $P = (A + B)[\mathrm{OH}] - P_{\mathrm{OH}}$, so $P(1 + P_{\mathrm{OH}}/P) = (1 + B/A)(1 - \delta)AP_{\mathrm{HOx}}/B$, and all three correction factors tend to $1$.

The two regimes are joint asymptotic limits; neither is obtained by raising $\mathrm{NO_x}$ alone at fixed VOC, since that can drive the peroxide share to zero without making $B/A$ small (with $A = k_H = P_{\mathrm{HOx}} = 1$, $P_{\mathrm{OH}} = 0$ and $B = C = n \to \infty$, the exact $P$ tends to $1$ while $AP_{\mathrm{HOx}}/B \to 0$). Any positive nitric acid termination makes the true $P$ strictly smaller than the $\mathrm{NO_x}$-limited expression, and the exact identity in (3) shows how the three neglected effects enter the VOC-limited one. As functions of the individual species, the $\mathrm{NO_x}$-limited expression is linear in $[\mathrm{NO}]$ and independent of VOC, and the VOC-limited one is proportional to $[\mathrm{VOC}]$ and inversely proportional to $[\mathrm{NO_2}]$; at a fixed $[\mathrm{NO_2}]/[\mathrm{NO}]$ ratio they increase and decrease, respectively, with total $\mathrm{NO_x}$. This is the radical-budget picture behind the two branches of the classical ozone isopleth diagram; these sensitivities belong to the limiting expressions, not to ozone concentrations or emissions in general, and the lumping of organic peroxy radicals, the fixed $P_{\mathrm{HOx}}$ and the single VOC reactivity are simplifications.

## Depends on

- [Peroxy-radical tropospheric ozone production and Leighton ratio exceedance](peroxy-radical-ozone-production-and-leighton-deviation.md)

## Proof depends on

- [Peroxy-radical tropospheric ozone production and Leighton ratio exceedance](peroxy-radical-ozone-production-and-leighton-deviation.md)

## Sources

- S. Sillman, The relation between ozone, NOx and hydrocarbons in urban and polluted rural environments, Atmos. Environ. 33 (1999), 1821–1845, [DOI:10.1016/S1352-2310(98)00345-8](https://doi.org/10.1016/S1352-2310%2898%2900345-8)
- D. J. Jacob, Introduction to Atmospheric Chemistry, Princeton University Press (1999), Section 12.2 and its problem on NOx- and hydrocarbon-limited regimes for ozone production; digital edition [DOI:10.1515/9781400841547](https://doi.org/10.1515/9781400841547)
