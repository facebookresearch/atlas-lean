# Well-posedness of delayed replicator dynamics

This page concerns a symmetric two-strategy game in which the offspring of each strategy appear after a delay that depends on the strategy. It asks for which payoffs and initial data the delayed system for the frequency of $C$ and the population size has a solution for all times.

Consider a symmetric two-player game with strategies $C$ and $D$ and payoff matrix $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ ($a,b$ are the payoffs of $C$ against $C,D$; $c,d$ those of $D$). Let $p_C(t),p_D(t)\ge 0$ be the numbers of $C$- and $D$-players, $p=p_C+p_D$, and $x=p_C/p$. The average payoffs are $U_C(t)=a x(t)+b(1-x(t))$ and $U_D(t)=c x(t)+d(1-x(t))$. Individuals die at rate $1$ and offspring of a $C$- (resp. $D$-) player appear $\tau_C\ge 0$ (resp. $\tau_D\ge 0$) time units after the game that produced them, so that

$$\frac{dp_i}{dt}=-p_i(t)+p_i(t-\tau_i)\,U_i(t-\tau_i),\qquad i=C,D.$$

The frequency $x$ then satisfies the non-closed equation

$$\frac{dx}{dt}=\frac{x(t-\tau_C)p(t-\tau_C)U_C(t-\tau_C)\bigl(1-x(t)\bigr)-\bigl(1-x(t-\tau_D)\bigr)p(t-\tau_D)U_D(t-\tau_D)\,x(t)}{p(t)},$$

coupled with $\frac{dp}{dt}=-p(t)+p_C(t-\tau_C)U_C(t-\tau_C)+p_D(t-\tau_D)U_D(t-\tau_D)$, with initial data $x=\varphi_x$, $p=\varphi_p$ on $[-\tau_M,0]$, $\tau_M=\max\{\tau_C,\tau_D\}$.

**Theorem.** If $a,b,c,d\ge 0$, and $\varphi_x,\varphi_p$ are continuous with $0\le\varphi_x\le 1$, $\varphi_p\ge 0$ and $\varphi_p(0)>0$, the system has a unique non-negative solution defined on $[0,\infty)$.

## Remarks

Miękisz and Bodnar state no sign condition on the payoffs. Their Proposition 1 reads: "If the initial functions $\varphi_x$ and $\varphi_p$ are continuous on $[-\tau_M, 0)$ and non-negative, then there exists a unique non-negative solution of the system ((5), (7)) with initial conditions (8) well defined on the interval $[0, +\infty)$" (Section II.A). The statement takes the initial functions continuous on $[-\tau_M,0]$, where the initial conditions (8) are given, while Proposition 1 asks for continuity on $[-\tau_M,0)$. In their model $x$ is "the fraction of the population playing C", $x=p_C/p$, the frequency equation divides by $p(t)$, and the payoffs enter the update $p_i(t+\varepsilon)=(1-\varepsilon)p_i(t)+\varepsilon p_i(t-\tau_i)U_i(t-\tau_i)$ as offspring; the conditions $0\le\varphi_x\le 1$, $\varphi_p(0)>0$ and $a,b,c,d\ge 0$ of the statement make these presuppositions explicit. Without them the conclusion fails; see the Expansion.

## Expansion

The model comes from the discrete-time update $p_i(t+\varepsilon)=(1-\varepsilon)p_i(t)+\varepsilon p_i(t-\tau_i)U_i(t-\tau_i)$; dividing the update for $p_C$ by the one for $p$ and letting $\varepsilon\to0$ gives the frequency equation. Existence follows from the method of steps: on $[0,\tau_M]$ the delayed terms are known functions, the equation for $p$ is linear, and then the equation for $x$ is linear in $x(t)$.

Derived here, not stated in the source: the conditions of the theorem are needed. With $\varphi_p\equiv 0$ the population stays $0$ and the frequency equation divides by $0$. With $a=d=1$, $b=c=2$, $\tau_C=\tau_D=1$, $\varphi_x\equiv 10$ and $\varphi_p\equiv 1$, the history has $p_C=10$, $p_D=-9$, $U_C=-8$ and $U_D=11$, so $p'=-p-179$ and $p(t)=-179+180e^{-t}$ vanishes at $t=\ln(180/179)<1$. With $a=b=c=d=-1$, $\tau_C=\tau_D=1$, $\varphi_x\equiv 1/2$ and $\varphi_p\equiv 1$, $p'=-p-1$ and $p(t)=-1+2e^{-t}$ vanishes at $t=\ln 2$. Under the stated conditions the method of steps gives $p(t)\ge\varphi_p(0)e^{-t}>0$, since the delayed terms of the equation for $p$ are non-negative, and $x$ stays in $[0,1]$, since $x'\ge 0$ where $x=0$ and $x'\le 0$ where $x=1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Miękisz and M. Bodnar, *Evolution of populations with strategy-dependent time delays*, Phys. Rev. E 103 (2021), 012414, <https://doi.org/10.1103/PhysRevE.103.012414>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:2102.03823v1.
- J. Miękisz and M. Bodnar, *Evolution of populations with strategy-dependent time delays*, arXiv:2102.03823v1 (2021), Section II.A (Proposition 1), <https://doi.org/10.48550/arXiv.2102.03823>.
