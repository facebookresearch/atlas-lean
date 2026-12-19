# Remaining carbon budget formula from TCRE and non-CO2 forcing

In the additive peak-warming model with constant TCRE and given non-$\mathrm{CO_2}$, commitment and feedback terms, peak warming stays at or below a limit exactly when future net cumulative emissions $B$ do not exceed $B_{\max}=(\Delta T_{\mathrm{lim}}-\Delta T_{\mathrm{hist}}-\Delta T_{\mathrm{nonCO_2}}-\Delta T_{\mathrm{ZEC}})/\mathrm{TCRE}-E_{\mathrm{ESFB}}$.

Measure cumulative $\mathrm{CO_2}$ emissions in a fixed mass unit, for example $\mathrm{GtCO_2}$, and warming in kelvin. Let $\Delta T_{\mathrm{hist}}$ be the human-induced warming to date and $B$ the actual net cumulative $\mathrm{CO_2}$ emissions from now until net-zero $\mathrm{CO_2}$, and assume that peak warming is

$$
T_{\mathrm{peak}}=\Delta T_{\mathrm{hist}}+\mathrm{TCRE}\,(B+E_{\mathrm{ESFB}})+\Delta T_{\mathrm{nonCO_2}}+\Delta T_{\mathrm{ZEC}},
$$

where $\mathrm{TCRE}>0$ is the transient climate response to cumulative emissions (kelvin per unit mass), $\Delta T_{\mathrm{nonCO_2}}$ the additional non-$\mathrm{CO_2}$ warming between now and the time of peak warming, $\Delta T_{\mathrm{ZEC}}$ the zero-emissions commitment after net zero, and $E_{\mathrm{ESFB}}\ge0$ the $\mathrm{CO_2}$ released by Earth-system feedbacks not represented in TCRE, such as permafrost thaw, all treated as given numbers. Put $N=\Delta T_{\mathrm{lim}}-\Delta T_{\mathrm{hist}}-\Delta T_{\mathrm{nonCO_2}}-\Delta T_{\mathrm{ZEC}}$ and define the remaining budget $B_{\max}=N/\mathrm{TCRE}-E_{\mathrm{ESFB}}$.

**Theorem.** (1) $T_{\mathrm{peak}}\le\Delta T_{\mathrm{lim}}$ if and only if $B\le B_{\max}$, with equality of the two sides exactly when $B=B_{\max}$. (2) The budget is positive if $N>\mathrm{TCRE}\,E_{\mathrm{ESFB}}$, zero if $N=\mathrm{TCRE}\,E_{\mathrm{ESFB}}$ (then zero future net emissions attain the limit), and negative if $N<\mathrm{TCRE}\,E_{\mathrm{ESFB}}$; only in the last case does meeting the limit in this model require net removal of $\mathrm{CO_2}$, and removals cannot undo a peak that has already exceeded the limit. (3) The sensitivities are

$$
\frac{\partial B_{\max}}{\partial\Delta T_{\mathrm{lim}}}=\frac{1}{\mathrm{TCRE}},\qquad \frac{\partial B_{\max}}{\partial\Delta T_{\mathrm{nonCO_2}}}=-\frac{1}{\mathrm{TCRE}},\qquad \frac{\partial B_{\max}}{\partial\,\mathrm{TCRE}}=-\frac{N}{\mathrm{TCRE}^2},
$$

so avoiding $0.1$ K of non-$\mathrm{CO_2}$ warming enlarges the budget by $0.1\,\mathrm{K}/\mathrm{TCRE}$, and replacing TCRE by $(1+\epsilon)\,\mathrm{TCRE}$ with $\epsilon>-1$ multiplies the part $N/\mathrm{TCRE}$ by $1/(1+\epsilon)$.

## Depends on

- [Transient climate response to cumulative emissions (TCRE)](../../carbon-cycle-feedbacks-and-impulse-response/transient-climate-response-to-cumulative-emissions.md)

## Proof depends on

- [Transient climate response to cumulative emissions (TCRE)](../../carbon-cycle-feedbacks-and-impulse-response/transient-climate-response-to-cumulative-emissions.md)

## Expansion

$T_{\mathrm{peak}}$ is a strictly increasing affine function of $B$ with slope $\mathrm{TCRE}>0$, and $T_{\mathrm{peak}}=\Delta T_{\mathrm{lim}}$ exactly at $B=B_{\max}$; this gives (1). The sign of $B_{\max}$ is that of $N-\mathrm{TCRE}\,E_{\mathrm{ESFB}}$ because $\mathrm{TCRE}>0$, giving (2). The sensitivities are the partial derivatives of $N/\mathrm{TCRE}-E_{\mathrm{ESFB}}$, using $\partial N/\partial\Delta T_{\mathrm{lim}}=1$ and $\partial N/\partial\Delta T_{\mathrm{nonCO_2}}=-1$. The model describes peak warming along a path from the present; it says nothing about reversing warming already realized.

## Sources

- J. Rogelj, P. M. Forster, E. Kriegler, C. J. Smith, and R. Séférian, Estimating and tracking the remaining carbon budget for stringent climate targets, Nature 571 (2019), 335–342, [DOI:10.1038/s41586-019-1368-z](https://doi.org/10.1038/s41586-019-1368-z)
- H. D. Matthews, K. B. Tokarska, Z. R. J. Nicholls, et al., Opportunities and challenges in using remaining carbon budgets to guide climate policy, Nature Geosci. 13 (2020), 769–779, [DOI:10.1038/s41561-020-00663-3](https://doi.org/10.1038/s41561-020-00663-3)
