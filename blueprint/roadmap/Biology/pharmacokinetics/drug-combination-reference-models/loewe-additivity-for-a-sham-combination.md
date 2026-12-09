# Loewe additivity for a sham combination

Let $E_{\min} < E_{\max}$, $m > 0$ and $\lambda > 0$, and let both agents of a combination be the same drug, with the four-parameter log-logistic (Hill) dose–effect curve $f(x) = E_{\min} + (E_{\max} - E_{\min})\,\dfrac{(x/m)^{\lambda}}{1 + (x/m)^{\lambda}}$ for doses $x \ge 0$ and the dose $X(y) = m \left( \dfrac{y - E_{\min}}{E_{\max} - y} \right)^{1/\lambda}$ producing an effect $E_{\min} < y < E_{\max}$. For doses $x_1, x_2 \ge 0$ with $x_1 + x_2 > 0$, the Loewe reference effect $y_{\mathrm{LOEWE}}$, the solution $y$ of $\dfrac{x_1}{X(y)} + \dfrac{x_2}{X(y)} = 1$, is

$$y_{\mathrm{LOEWE}} \;=\; f(x_1 + x_2) \;=\; E_{\min} + (E_{\max} - E_{\min})\,\frac{\bigl((x_1 + x_2)/m\bigr)^{\lambda}}{1 + \bigl((x_1 + x_2)/m\bigr)^{\lambda}},$$

the single-agent response at the pooled dose $x_1 + x_2$. Yadav, Wennerberg, Aittokallio and Tang note that this "shows that" $y_{\mathrm{LOEWE}}$ "is equal to the single drug response at dose" $x_1 + x_2$ "in a sham experiment, which has been an important justification of the Loewe additivity model."

## Depends on

- [Characterization of Loewe additivity by the combination index](loewe-additivity-characterization.md)

## Remarks

The source's version. The same passage adds that $y_{\mathrm{LOEWE}}$ "is expected to be lower than the achievable effects of both individual drugs according to Eq. (7), i.e.," $y_{\mathrm{LOEWE}} < \min\bigl(E^{(1)}_{\max}, E^{(2)}_{\max}\bigr)$ (see also its Fig. 1B).

## Sources

- B. Yadav, K. Wennerberg, T. Aittokallio and J. Tang, "Searching for drug synergy in complex dose–response landscapes using an interaction potency model", Computational and Structural Biotechnology Journal 13 (2015), 504–513, Section 2.1, Eqs. (10)–(11), the text after Eq. (11) and Fig. 1B, <https://doi.org/10.1016/j.csbj.2015.09.001>, PMCID: PMC4759128 (copy read: the PMC full text, <https://pmc.ncbi.nlm.nih.gov/articles/PMC4759128/>).
