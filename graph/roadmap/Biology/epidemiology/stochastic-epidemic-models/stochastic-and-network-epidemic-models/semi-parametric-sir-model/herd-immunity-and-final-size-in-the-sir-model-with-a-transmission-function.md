# Herd immunity and final size in the SIR model with a transmission function

**Model.** In the semi-parametric SIR (SPSIR) model the scalar transmission rate is replaced by a function $a:(0,1]\to(0,\infty)$ of the susceptible fraction:

$$\dot x=-a(x)\,y,\qquad \dot y=a(x)\,y-cy,\qquad \dot z=cy,$$

where $x,y,z$ are the susceptible, infected and recovered proportions ($x+y+z=1$) and $c>0$ is the recovery rate. The classical SIR model is $a(x)=\beta x$.

**Theorem.** Let $a$ be positive and continuous on $(0,1]$ and let $c>0$. A *solution* is a triple $(x,y,z)$ of functions on $[0,\infty)$ that satisfies the three equations at every $t\ge0$, with right derivatives at $t=0$, and has $x(t)\in(0,1]$ for every $t\ge0$. In items 1 to 4, $(x,y,z)$ is a solution with $y(0)>0$, $z(0)\ge0$ and $x(0)+y(0)+z(0)=1$.

*(1)* $x$ is strictly decreasing and $z$ is strictly increasing; both converge, and $y(t)\to1-x(\infty)-z(\infty)$.

*(2)* If $a$ crosses $c$ at a point $x^*\in(0,x(0))$, that is, $a<c$ on $(0,x^*)$ and $a>c$ on $(x^*,1]$, then the infected proportion rises strictly up to a time at which $x=x^*$ and falls strictly from then on. If $a<c$ on all of $(0,x(0)]$, then $y$ is strictly decreasing from the start.

*(3)* The solution is given implicitly, for every $t\ge0$, by

$$t=\int_{x(0)}^{x(t)}\frac{dv}{a(v)\Big\{v-x(0)-y(0)-c\int_{x(0)}^{v}\frac{du}{a(u)}\Big\}},\qquad y(t)-y(0)=x(0)-x(t)+c\int_{x(0)}^{x(t)}\frac{du}{a(u)}.$$

*(4)* If $a$ is nondecreasing and $v^*\in(0,x(0))$ solves $v^*-x(0)-y(0)-c\int_{x(0)}^{v^*}\frac{du}{a(u)}=0$, then herd immunity is reached, only asymptotically, with final susceptible fraction $v^*$: $x(t)\to v^*$ and $x(t)>v^*$ for every $t\ge0$.

*(5)* The equation in item 4 can be tested on the initial data alone, whether or not a solution exists for all times. If $a$ is nondecreasing and $x_0,y_0>0$ with $x_0+y_0\le1$, then $v-x_0-y_0-c\int_{x_0}^{v}\frac{du}{a(u)}=0$ has exactly one root $v$ in $(0,x_0)$ if and only if

$$c\int_0^{x_0}\frac{du}{a(u)}>x_0+y_0,$$

where the integral may be infinite.

*(6)* Suppose $a$ is strictly increasing and $c\int_0^1\frac{du}{a(u)}>1$, and for every sufficiently small $\epsilon>0$ let $(x_\epsilon,y_\epsilon,z_\epsilon)$ be a solution with $x_\epsilon(0)=1-\epsilon$, $y_\epsilon(0)=\epsilon$ and $z_\epsilon(0)=0$. If $a(1)>c$, then $v-1-c\int_1^v\frac{du}{a(u)}=0$ has a unique root $v_0$ in $(0,1)$, this root lies below every $x^*\in(0,1]$ with $a(x^*)=c$, and $x_\epsilon(\infty)\to v_0$ as $\epsilon\to0$. If $a(1)\le c$, then $x_\epsilon(\infty)\to1$.

## Remarks

The source's claims beyond the statement above. Gouriéroux and Lu write the crossing point of item 2 as $a^{-1}(c)$: the infected proportion has a peak if $a^{-1}(c)\in(0,x(0))$ and decreases from the start if $a^{-1}(c)>x(0)$ (Proposition 2). This supposes that $c$ is a value of $a$; if $c>a(1)$ and $a$ is nondecreasing, there is no crossing and $y$ decreases from the start.

They read an $a(x)/x$ that is increasing in $x$, and so decreases as $x$ falls during the epidemic, as the mark of heterogeneous "mover–stayer" populations, in which the most exposed are infected first (Section 2.1). For an initially almost fully susceptible population the condition of item 5 reads $c\int_0^1\frac{du}{a(u)}>1$ (Corollary 2). If $a$, $x_0$ and $y_0$ are as in item 5 and $c\int_0^{x_0}\frac{du}{a(u)}<x_0+y_0$, no solution with $x(0)=x_0$ and $y(0)=y_0$ exists for all times: the susceptible proportion stays positive only up to a finite time and tends to $0$ there (Proposition 4). Unlike in the classical model, the final size is not a function of the initial reproduction number $a(1)/c$ alone: it depends on the whole transmission function (Section 2.3). In the paper the transmission function is then made a stochastic process, which turns the reproduction number, the peak and the final size into random quantities.

## Expansion

Dividing $\dot y$ by $\dot x$ gives $dy/dx=-1+c/a(x)$, which integrates to the relation between $y$ and $x$ in item 3; substituting into $\dot x=-a(x)y$ and separating variables yields the time integral. Herd immunity corresponds to a zero of $y$ as a function of $x$ inside $(0,x(0))$, and monotonicity of $a$ makes this zero unique; the integral $\int dv/(a(v)\{\cdots\})$ diverges at $v^*$, so it is reached only as $t\to\infty$. For $a(x)=\beta x$ item 6 recovers the classical final-size equation $\log x(\infty)=\tfrac{\beta}{c}(x(\infty)-1)$.

## Sources

- Christian Gouriéroux, Yang Lu, "SIR Model with Stochastic Transmission", arXiv:2011.07816 (2020), Section 2, Propositions 1–5 and Corollaries 1–3, <https://doi.org/10.48550/arXiv.2011.07816>.
