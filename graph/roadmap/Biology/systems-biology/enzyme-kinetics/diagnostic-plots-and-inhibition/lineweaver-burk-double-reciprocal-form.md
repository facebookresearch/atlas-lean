# Lineweaver–Burk double-reciprocal form

For positive substrate concentrations the reciprocal of a Michaelis–Menten rate is an affine function of the reciprocal substrate concentration, $1/v=1/V+(K_m/V)(1/s)$: plotted as $1/v$ against $1/s$ it is a straight line of slope $K_m/V$ that meets the $1/v$ axis at $1/V$ and the $1/s$ axis at $-1/K_m$.

**Statement.** Let $V>0$ and $K_m>0$, and let $v(s)=Vs/(K_m+s)$ be the [Michaelis–Menten rate law](../michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md). For every $s>0$, $v(s)>0$ and

$$\frac{1}{v(s)}=\frac{1}{V}+\frac{K_m}{V}\cdot\frac{1}{s}.$$

Equivalently, the points $(1/s,\,1/v(s))$, $s>0$, are exactly the points of the line $y=1/V+(K_m/V)\,x$ with $x>0$. That line has slope $K_m/V$, $y$-intercept $1/V$ and $x$-intercept $-1/K_m$, so $V$ and $K_m$ are recovered from any two of these three numbers.

## Context

Undergraduate biochemistry. The double-reciprocal plot is the most common way to display inhibition patterns, because the linear mixed-inhibition law keeps the plot straight at each inhibitor level ([double-reciprocal lines under inhibition](double-reciprocal-lines-under-linear-mixed-inhibition.md)). The same data in the [Hanes–Woolf](hanes-woolf-form.md) and [Eadie–Hofstee](eadie-hofstee-form.md) coordinates give other straight lines with the same information.

## Expansion

For $s>0$ the denominator $K_m+s$ is positive, so $v(s)=Vs/(K_m+s)>0$ and $1/v=(K_m+s)/(Vs)=K_m/(Vs)+1/V$. Conversely every $x>0$ is $1/s$ for $s=1/x$. The $x$-intercept solves $1/V+(K_m/V)x=0$.

Statement prerequisites:

- [Michaelis–Menten rate law](../michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md)

Proof prerequisites:

- [Michaelis–Menten rate law](../michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md)

## Remarks

The source's claims beyond the statement above. Dowd and Riggs (1965), p. 863: "taking the reciprocal of v tends to give undue emphasis to the smallest values of v which are just the ones likely to have the greatest percentage error"; Discussion, p. 867: "The main defect of the Lineweaver-Burk plot is that when the reciprocals of the variables are plotted, the smallest value of v plays an inordinately important part in determining the position of the fitted line."

## Sources

- J. E. Dowd and D. S. Riggs, "A comparison of estimates of Michaelis–Menten kinetic constants from various linear transformations", *Journal of Biological Chemistry* 240(2) (1965) 863–869, open-access copy read at <https://www.jbc.org/article/S0021-9258(17)45254-9/pdf>: Equations 1 and 1c (the double-reciprocal transformation, "the Lineweaver–Burk, or double reciprocal method", with $V_{\max}$ the reciprocal of the $1/v$ intercept and $-1/K_m$ the $1/C_S$ intercept), and the discussion following them (the three linear forms are equally accurate only for errorless data; reciprocals of $v$ give undue weight to the least accurate rates; the Lineweaver–Burk estimates were markedly inferior in their simulations).
- NC-IUB Panel on Enzyme Kinetics, "Symbolism and terminology in enzyme kinetics, Recommendations 1981", *European Journal of Biochemistry* 128 (1982) 281–291; web version Section 4.2, Eq. (10), <https://iubmb.qmul.ac.uk/kinetics/ek4t6.html>.
