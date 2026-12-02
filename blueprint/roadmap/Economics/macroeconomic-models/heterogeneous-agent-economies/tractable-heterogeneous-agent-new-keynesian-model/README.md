# Tractable heterogeneous-agent New Keynesian model

In Bilbiie's THANK model with hand-to-mouth share $0 < \lambda < 1$, $\lambda\chi < 1$, $\sigma, \kappa > 0$, under the Taylor rule
$i_t = \phi\pi_t$ ($\phi \ge 0$) and the static Phillips curve $\pi_t = \kappa c_t$, the log-linear economy reduces to
$c_t = \nu\mathbb{E}_tc_{t+1}$. If the information structure admits a sunspot (a bounded, nonzero time-1 shock with zero mean
given time-0 information), zero is the only bounded solution exactly when $|\nu| < 1$. When
$\delta = 1 + (\chi - 1)\frac{1-s}{1-\lambda\chi} \ge 0$ this holds if and only if
$\phi > 1 + (\delta - 1)\big/\bigl(\kappa\sigma\tfrac{1-\lambda}{1-\lambda\chi}\bigr)$, and the Taylor principle $\phi > 1$ suffices
exactly when $\chi \le 1$, that is, when inequality is procyclical or acyclical.

## Idea

Two household types, savers and hand-to-mouth, with idiosyncratic switching risk, give an aggregate Euler equation
$c_t = \delta\mathbb{E}_tc_{t+1} - \sigma\frac{1-\lambda}{1-\lambda\chi}(i_t - \mathbb{E}_t\pi_{t+1})$. Countercyclical inequality
($\chi > 1$) makes good news about future income reduce the need to self-insure, so expectations are compounded
($\delta > 1$), and self-fulfilling sunspots survive policy rules that would rule them out in the representative-agent
model: the central bank must respond more strongly than one for one to inflation.

## Statements

- [Taylor principle in the THANK model](hank-taylor-principle.md)
- [THANK aggregate-demand block](thank-aggregate-demand-block.md) — the reduced model

## Sources

- F. O. Bilbiie, "Monetary policy and heterogeneity: an analytical framework", *Review of Economic Studies* 92(4):2398–2436, 2025, <https://doi.org/10.1093/restud/rdae066>, Sections 2–3.
