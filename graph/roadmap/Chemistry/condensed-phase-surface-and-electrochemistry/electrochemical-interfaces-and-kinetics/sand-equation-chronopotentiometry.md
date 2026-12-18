# Sand Equation for Chronopotentiometric Transition Time

Under a constant applied current density and semi-infinite linear diffusion, the surface concentration of the electroactive species decreases like the square root of time and vanishes at the Sand transition time, for which the product of current density and the square root of the transition time is independent of the current.

Let $D>0$ be the diffusion coefficient and $c^*>0$ the bulk concentration of the reactant, consumed at the electrode $x=0$ by an $n$-electron reaction ($n\ge1$) at constant current density $i>0$; $F$ is the Faraday constant. Let $c(x,t)$, $x\ge0$, $t\ge0$, be the bounded solution of

$$
\partial_tc=D\,\partial_x^2c\quad(x>0,\ t>0),\qquad c(x,0)=c^*,\qquad D\,\partial_xc(0,t)=\frac{i}{nF},\qquad c(x,t)\to c^*\ (x\to\infty).
$$

Then, with $\operatorname{erfc}$ the complementary error function,

$$
c(x,t)=c^*-\frac{2i}{nF}\left[\sqrt{\frac{t}{\pi D}}\,e^{-x^2/(4Dt)}-\frac{x}{2D}\operatorname{erfc}\!\left(\frac{x}{2\sqrt{Dt}}\right)\right],
$$

and in particular

$$
c(0,t)=c^*-\frac{2i\sqrt{t}}{nF\sqrt{\pi D}}.
$$

Hence $c(0,t)>0$ for $0\le t<\tau$ and $c(0,\tau)=0$ exactly at the transition time $\tau>0$ determined by

$$
\frac{i\,\tau^{1/2}}{c^*}=\frac{nF(\pi D)^{1/2}}{2},
$$

so $i\tau^{1/2}$ depends only on $c^*$, $n$ and $D$, not on $i$. The model is meaningful on $[0,\tau]$, where $c\ge0$.

## Context

The Sand equation is the founding result of chronopotentiometry: the measured transition time gives the diffusion coefficient or the concentration of the electroactive species, and the constancy of $i\tau^{1/2}$ diagnoses diffusion control.

## Depends on

None.

## Proof depends on

None.

## Expansion

Write $c=c^*-w$; then $w$ solves the heat equation with zero initial data and constant Neumann flux $-D\partial_xw(0,t)=i/(nF)$. Laplace transformation in $t$ gives $\hat w(x,s)=\frac{i}{nF}\,\frac{e^{-x\sqrt{s/D}}}{s\sqrt{sD}}$, whose inverse is the displayed profile; alternatively one checks directly that the formula solves the equation, has the stated flux at $x=0$ (the derivative of the bracket at $x=0$ equals $-1/(2D)$), vanishes initially and decays at infinity. Uniqueness among bounded solutions follows from the maximum principle (or Widder's uniqueness theorem for the heat equation on the half-line). Setting $x=0$ gives the surface concentration, which is strictly decreasing in $t$, and solving $c(0,\tau)=0$ gives the Sand equation. Key sub-lemmas: the Laplace inversion $\mathcal{L}^{-1}[s^{-3/2}e^{-a\sqrt{s}}]$ and uniqueness for the Neumann heat problem in the bounded class.

## Sources

- [H. J. S. Sand, On the concentration at the electrodes in a solution, with special reference to the liberation of hydrogen by electrolysis of a mixture of copper sulphate and sulphuric acid, Phil. Mag. 1 (1901) 45–79](https://doi.org/10.1080/14786440109462590)
