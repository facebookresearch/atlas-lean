# Law and correlation of a two-risk Bernoulli individual model

Let $B_1, B_2$ be measurable real random variables on a probability space, positive almost surely, independent and identically distributed with common distribution function $G(x)=\Pr\{B_1\le x\}$, mean $m$ and finite variance $s^2$. Finite second moment is required explicitly: $\mathbb E[B_1^2]<\infty$, and identical distribution gives the same condition for $B_2$. The random vector $(B_1,B_2)$ is independent of a measurable real random vector $(I_1, I_2)$ taking values in $\{0, 1\}^2$ almost surely, with $\Pr\{I_1 = 1, I_2 = 1\} = p_{11}$, $\Pr\{I_1 = 1, I_2 = 0\} = p_{10}$, $\Pr\{I_1 = 0, I_2 = 1\} = p_{01}$ and $\Pr\{I_1 = 0, I_2 = 0\} = p_{00}$. Put $X_i = I_i B_i$ and $X = X_1 + X_2$, and write $\bar G = 1 - G$ and $\bar G^{(2)}(x)=\Pr\{B_1+B_2>x\}$ for the survival function of $B_1 + B_2$, with $S_X(x)=\Pr\{X>x\}$. Then for real $x \ge 0$

$$S_X(x) = p_{11}\, \bar G^{(2)}(x) + (p_{10} + p_{01})\, \bar G(x),$$

and $\mathbb E[X_1] = m\,(p_{11} + p_{10})$, $\mathbb E[X_2] = m\,(p_{11} + p_{01})$, $\mathrm{Var}[X_1]$ $= (p_{11} + p_{10})\,\bigl[s^2 + m^2\,(1 - p_{11} - p_{10})\bigr]$, $\mathrm{Var}[X_2]$ $= (p_{11} + p_{01})\,\bigl[s^2 + m^2\,(1 - p_{11} - p_{01})\bigr]$ and

$$\mathrm{Cov}[X_1, X_2] = m^2\,\bigl[p_{11} - (p_{11} + p_{10})(p_{11} + p_{01})\bigr].$$

## Expansion

Statement prerequisites:

This page states its model in full and uses no other page's definitions.

Proof prerequisites:

The computation uses only conditioning on the four values of $(I_1, I_2)$ and the independence of $(I_1, I_2)$, $B_1$ and $B_2$. Given $(1,1)$, $X = B_1 + B_2$; given $(1,0)$ or $(0,1)$, $X$ is $B_1$ or $B_2$; given $(0,0)$, $X = 0$, which exceeds no $x \ge 0$. For the moments, $\mathbb E[X_1] = \Pr\{I_1 = 1\}\, m$, $\mathbb E[X_1^2] = \Pr\{I_1 = 1\}\,(s^2 + m^2)$ and $\mathbb E[X_1 X_2] = \Pr\{I_1 = I_2 = 1\}\, m^2$, and likewise for $X_2$.

## Sources

- J. Cai and K. S. Tan, "Optimal retention for a stop-loss reinsurance under the VaR and CTE risk measures", *ASTIN Bulletin* 37(1):93–112, 2007, <https://doi.org/10.2143/AST.37.1.2020800>, Section 4.3, model (4.4) and Example 4.3 (the source names the four probabilities $a, b, c, d$).
