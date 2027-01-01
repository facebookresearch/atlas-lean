# Farrell-Shapiro external-effect welfare test

A privately profitable Cournot merger raises total surplus whenever its external effect on consumers and nonmerging rivals is nonnegative, and that effect is signed locally by comparing the insiders' market share with the response-weighted shares of the outsiders.

**Setting.** The Cournot setting of the Farrell-Shapiro price result, with insiders $I$ and outsiders $O$. Fix insiders' total output $x_I$; outsiders play Cournot among themselves, giving total output $X(x_I)$ and shares $s_j=x_j/X$. On differentiable path segments use the following formula for active outsiders $o\in O$; for outsiders at zero output throughout a segment set $\lambda_o=0$. Apply the differential formula on the interiors of those segments and integrate across participation changes where the path is piecewise differentiable. For an active outsider define

$$
\lambda_o=-\frac{P'(X)+x_oP''(X)}{c_o''(x_o)-P'(X)}>0 .
$$

The external effect $E$ is consumer surplus plus outsiders' profits.

**Theorem (Farrell and Shapiro 1990).** (a) Along the outsiders' equilibrium path, $dx_o=-\lambda_o\,dX$ and

$$
dE=-P'(X)\,X\,dX\Big(s_I-\sum_{o\in O}\lambda_os_o\Big),\qquad s_I=\sum_{i\in I}s_i .
$$

Hence for a small reduction in insiders' output that lowers $X$ the first-order change $dE$ is positive iff $\sum_{o\in O}\lambda_os_o>s_I$.

(b) If a merger lowers total output and $\sum_{o}\lambda_os_o\ge s_I$ at every point of the path from the premerger to the postmerger insider output, then $E$ does not fall; if the merger is also privately profitable, total surplus rises.

## Depends on

- [Farrell-Shapiro mergers raise price absent synergies](farrell-shapiro-merger-price.md)
- [Cournot game with general demand](../oligopoly-and-product-differentiation/cournot-game-general-demand.md)

## Proof depends on

- [Cournot game with general demand](../oligopoly-and-product-differentiation/cournot-game-general-demand.md)

## Expansion

- Differentiate each outsider's first-order condition to get $(P'-c_o'')dx_o=-(P'+x_oP'')dX$, that is $dx_o=-\lambda_o\,dX$.
- Consumer surplus changes by $-XP'dX$; outsider profit changes by $(P-c_o')dx_o+x_oP'dX=x_oP'(dX-dx_o)$ by the envelope condition.
- Summing gives $dE=-P'dX\big(x_I-\sum_o\lambda_ox_o\big)$; divide by $X$ for shares.
- Integrate along the path for (b); total surplus equals insiders' profit plus $E$.

## Sources

- Joseph Farrell and Carl Shapiro, Horizontal mergers: an equilibrium analysis, American Economic Review 80(1) (1990), 107-126. Related record: [Profitable horizontal mergers and welfare, in Applied Industrial Economics (Cambridge University Press, 1998), 340-367](https://doi.org/10.1017/cbo9780511522048.020)
