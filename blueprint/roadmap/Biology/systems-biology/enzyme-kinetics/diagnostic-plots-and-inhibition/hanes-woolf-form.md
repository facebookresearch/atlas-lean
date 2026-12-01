# Hanes–Woolf form

For positive substrate concentrations a Michaelis–Menten rate satisfies $s/v=K_m/V+s/V$: plotted as $s/v$ against $s$ it is a straight line of slope $1/V$ that meets the $s/v$ axis at $K_m/V$ and the $s$ axis at $-K_m$.

**Statement.** Let $V>0$ and $K_m>0$, and let $v(s)=Vs/(K_m+s)$ be the [Michaelis–Menten rate law](../michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md). For every $s>0$, $v(s)>0$ and

$$\frac{s}{v(s)}=\frac{K_m}{V}+\frac{1}{V}\,s.$$

The points $(s,\,s/v(s))$, $s>0$, are exactly the points of the line $y=K_m/V+x/V$ with $x>0$; it has slope $1/V$, $y$-intercept $K_m/V$ and $x$-intercept $-K_m$. Its slope and intercept are, respectively, the intercept and slope of the [double-reciprocal line](lineweaver-burk-double-reciprocal-form.md).

The identity is exact for the rate law; with measured rates the substrate concentration appears on both axes and the error of $v$ is transformed, so the three straight-line forms give different estimates from the same data.

## Context

Undergraduate biochemistry. Because slope and intercept swap between this plot and the double-reciprocal plot, names such as "slope inhibition constant" depend on the plot and are best avoided in favour of $K_{ic}$ and $K_{iu}$ of the [linear mixed-inhibition law](linear-mixed-inhibition-rate-law.md).

## Depends on

- [Michaelis–Menten rate law](../michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md)
- [Lineweaver–Burk double-reciprocal form](lineweaver-burk-double-reciprocal-form.md)

## Proof depends on

- [Michaelis–Menten rate law](../michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md)

## Expansion

For $s>0$, $v(s)>0$ and $s/v=(K_m+s)/V$. The comparison with the double-reciprocal line is a reading of the two equations: $K_m/V$ is the slope there and the intercept here, $1/V$ the intercept there and the slope here.

## Sources

- J. E. Dowd and D. S. Riggs, "A comparison of estimates of Michaelis–Menten kinetic constants from various linear transformations", *Journal of Biological Chemistry* 240(2) (1965) 863–869, open-access copy read at <https://www.jbc.org/article/S0021-9258(17)45254-9/pdf>: Equation 1b, $C_S/v=K_m/V_{\max}+(1/V_{\max})C_S$, and the remark that the independent variable then appears on both axes.
- NC-IUB Panel on Enzyme Kinetics, "Symbolism and terminology in enzyme kinetics, Recommendations 1981", *European Journal of Biochemistry* 128 (1982) 281–291; web version Section 6.4 (slope and intercept of a plot of $[\mathrm A]/v$ against $[\mathrm A]$ correspond to the intercept and slope of a plot of $1/v$ against $1/[\mathrm A]$, so slope and intercept symbols are ambiguous), <https://iubmb.qmul.ac.uk/kinetics/ek4t6.html>.
- The plot of $s/v$ against $s$ goes back to C. S. Hanes, "Studies on plant amylases: the effect of starch concentration upon the velocity of hydrolysis by the amylase of germinated barley", *Biochemical Journal* 26(5) (1932) 1406–1421, <https://pmc.ncbi.nlm.nih.gov/articles/PMC1261052/>; cited for history only, its scanned pages were not read for this page.
