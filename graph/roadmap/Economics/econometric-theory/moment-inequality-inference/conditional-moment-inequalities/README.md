# Conditional moment inequalities and instrument functions

For independent and identically distributed observations $W_i = (Y_i', X_i')'$, a conditional moment inequality model restricts a parameter $\theta$ by $E_F(m_j(W_i, \theta) \mid X_i) \ge 0$ or $= 0$ almost surely for known moment functions $m_j$; multiplying the moment functions by a collection $\mathcal{G}$ of instrument functions of $X_i$, such as indicators of countably many hypercubes or of boxes, and taking expectations (assumed to exist) turns it into infinitely many unconditional moment inequalities with identified set $\Theta_F(\mathcal{G})$.

## Idea

Conditional restrictions hold at every value of the conditioning variable, which a test based on finitely many moments cannot check. Indicators of small cubes or boxes localize the restriction near each point. The source gives a condition on $\mathcal{G}$ under which $\Theta_F(\mathcal{G})$ equals the conditional identified set and builds Cramér–von Mises and Kolmogorov–Smirnov tests and confidence sets on the unconditional moments; those results are not stated here.

## Statements

- [Conditional moment inequality models and instrument functions](conditional-moment-inequality-model.md)

## Sources

- D. W. K. Andrews and X. Shi, "Inference based on conditional moment inequalities", *Econometrica* 81(2):609–666, 2013, <https://doi.org/10.3982/ECTA9370>, Sections 2–3.
