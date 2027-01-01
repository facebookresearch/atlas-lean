# Can the five-site futile cycle have nine positive steady states?

**Question (the five-site case of the [sharpness conjecture](sharpness-conjecture-for-the-n-site-futile-cycle.md)).** Consider the sequential distributive cycle with substrate forms $S_0,\ldots,S_5$, kinase $E$ and phosphatase $F$. For each $i=0,\ldots,4$ the mass-action reactions are

$$S_i+E\rightleftharpoons ES_i\to S_{i+1}+E,\qquad S_{i+1}+F\rightleftharpoons FS_{i+1}\to S_i+F.$$

Use one positive real rate constant per directed reaction, and write $[X]$ for the concentration of species $X$. For positive real totals $E_{\mathrm{tot}},F_{\mathrm{tot}},S_{\mathrm{tot}}$, impose

$$\begin{aligned}
[E]+\sum_{i=0}^4[ES_i]&=E_{\mathrm{tot}},\\
{}[F]+\sum_{i=0}^4[FS_{i+1}]&=F_{\mathrm{tot}},\\
\sum_{i=0}^5[S_i]+\sum_{i=0}^4\bigl([ES_i]+[FS_{i+1}]\bigr)&=S_{\mathrm{tot}}.
\end{aligned}$$

Is there a single choice of the 30 rates and three totals for which **exactly nine distinct** strictly positive concentration vectors satisfy these equations and make all 18 concentration derivatives zero? There is no stability condition.

## Depends on

- [Reaction rates](../chemical-reaction-network-theory/multisite-phosphorylation/futile-cycle-steady-states/rates.md)
- [Positive steady states with prescribed totals](../chemical-reaction-network-theory/multisite-phosphorylation/futile-cycle-steady-states/positive-steady-states.md)

## Proof depends on

- [Free-enzyme parametrization of phosphorylation steady states](free-enzyme-parametrization-of-phosphorylation-steady-states.md)
- [Upper bound for the n-site futile cycle](../chemical-reaction-network-theory/multisite-phosphorylation/at-most-2n-1-steady-states-in-the-n-site-futile-cycle.md)

## Sources

- E. Feliu, N. Kaihnsa, T. de Wolff and O. Yürük, [Parameter Region for Multistationarity in n-Site Phosphorylation Networks](https://curis.ku.dk/ws/files/374844131/Parameter_Region_for_Multistationarity.pdf), *SIAM Journal on Applied Dynamical Systems* 22(3) (2023), §1, network (2) and conjecture, pp. 2025–2026; §2.1, (4), p. 2028. The question here specializes the conjecture on p. 2026 to $n=5$.
