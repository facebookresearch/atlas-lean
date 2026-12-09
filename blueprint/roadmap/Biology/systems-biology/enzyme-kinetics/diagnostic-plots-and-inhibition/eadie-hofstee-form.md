# Eadie–Hofstee form

For positive substrate concentrations a Michaelis–Menten rate satisfies $v=V-K_m\,(v/s)$: plotted as $v$ against $v/s$ it is a straight line of slope $-K_m$ that meets the $v$ axis at $V$ and the $v/s$ axis at $V/K_m$.

**Statement.** Let $V>0$ and $K_m>0$, and let $v(s)=Vs/(K_m+s)$ be the [Michaelis–Menten rate law](../michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md). For every $s>0$,

$$v(s)=V-K_m\,\frac{v(s)}{s}.$$

The points $(v(s)/s,\,v(s))$, $s>0$, are exactly the points of the line $y=V-K_m x$ with $0<x<V/K_m$: as $s$ runs from $0$ to $\infty$, $v/s$ strictly decreases from $V/K_m$ to $0$ and $v$ strictly increases from $0$ to $V$. The line has slope $-K_m$, $y$-intercept $V$ and $x$-intercept $V/K_m$.
## Context

Undergraduate biochemistry. Unlike the [double-reciprocal form](lineweaver-burk-double-reciprocal-form.md), this plot keeps the whole saturation range on a finite segment, so departures from Michaelis–Menten behaviour are easier to see. The ratio $V/K_m$ read off its $x$-intercept is the quantity that a competitive inhibitor lowers and an uncompetitive inhibitor leaves unchanged.

## Expansion

From $v(K_m+s)=Vs$, divide by $s>0$: $vK_m/s+v=V$. The map $s\mapsto v(s)/s=V/(K_m+s)$ is a strictly decreasing bijection of $(0,\infty)$ onto $(0,V/K_m)$, and on the line $y=V-K_mx$ the point with abscissa $x=V/(K_m+s)$ has ordinate $Vs/(K_m+s)=v(s)$.

Statement prerequisites:

- [Michaelis–Menten rate law](../michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md)

Proof prerequisites:

- [Michaelis–Menten rate law](../michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md)

## Remarks

The source's claims beyond the statement above. Dowd and Riggs (p. 863, discussion of Equations 1a–1c) note that a plot of $v$ against $v/C_S$ "will show some degree of inevitable correlation", and that for Equation 1a "both plotted variables are subject to error, and the ordinary method of fitting a line to the points by the method of least squares is theoretically no longer applicable".

## Sources

- J. E. Dowd and D. S. Riggs, "A comparison of estimates of Michaelis–Menten kinetic constants from various linear transformations", *Journal of Biological Chemistry* 240(2) (1965) 863–869, open-access copy read at <https://www.jbc.org/article/S0021-9258(17)45254-9/pdf>: Equation 1a, $v=V_{\max}-K_m(v/C_S)$, and the remark that in this form the dependent variable appears on both axes, so both plotted variables carry error and are correlated. Its references list B. H. J. Hofstee, *Science* 116 (1952) 329, for this plot.
