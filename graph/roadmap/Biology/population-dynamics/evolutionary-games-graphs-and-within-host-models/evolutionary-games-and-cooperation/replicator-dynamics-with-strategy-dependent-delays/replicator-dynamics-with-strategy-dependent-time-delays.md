# Replicator dynamics with strategy-dependent time delays

Consider a symmetric two-player game with strategies $C$ and $D$ and payoff matrix $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ ($a,b$ are the payoffs of $C$ against $C,D$; $c,d$ those of $D$). Let $p_C(t),p_D(t)\ge 0$ be the numbers of $C$- and $D$-players, $p=p_C+p_D$, and $x=p_C/p$. The average payoffs are $U_C(t)=a x(t)+b(1-x(t))$ and $U_D(t)=c x(t)+d(1-x(t))$. Individuals die at rate $1$ and offspring of a $C$- (resp. $D$-) player appear $\tau_C\ge 0$ (resp. $\tau_D\ge 0$) time units after the game that produced them, so that

$$\frac{dp_i}{dt}=-p_i(t)+p_i(t-\tau_i)\,U_i(t-\tau_i),\qquad i=C,D.$$

The frequency $x$ then satisfies the non-closed equation

$$\frac{dx}{dt}=\frac{x(t-\tau_C)p(t-\tau_C)U_C(t-\tau_C)\bigl(1-x(t)\bigr)-\bigl(1-x(t-\tau_D)\bigr)p(t-\tau_D)U_D(t-\tau_D)\,x(t)}{p(t)},$$

coupled with $\frac{dp}{dt}=-p(t)+p_C(t-\tau_C)U_C(t-\tau_C)+p_D(t-\tau_D)U_D(t-\tau_D)$, with initial data $x=\varphi_x$, $p=\varphi_p$ on $[-\tau_M,0]$, $\tau_M=\max\{\tau_C,\tau_D\}$.

**Well-posedness.** If $a,b,c,d\ge 0$, and $\varphi_x,\varphi_p$ are continuous with $0\le\varphi_x\le 1$, $\varphi_p\ge 0$ and $\varphi_p(0)>0$, the system has a unique non-negative solution defined on $[0,\infty)$.

**Stationary frequencies.** An interior stationary frequency is a frequency $\bar x\in(0,1)$ such that $x(t)=\bar x$ for all $t\ge 0$ and for some suitably chosen function $p(t)$. Assume $\tau_C\neq\tau_D$ and define, for $x\in[0,1]$ with $ax+b(1-x)>0$ and $cx+d(1-x)>0$,

$$F(x)=\frac{1}{\tau_C-\tau_D}\ln\frac{ax+b(1-x)}{cx+d(1-x)}+1-\frac{\bigl(cx+d(1-x)\bigr)^{\tau_C/(\tau_C-\tau_D)}}{\bigl(ax+b(1-x)\bigr)^{\tau_D/(\tau_C-\tau_D)}}.$$

If $F(\bar x)=0$ and $\bar\lambda=\frac{1}{\tau_C-\tau_D}\ln\frac{a\bar x+b(1-\bar x)}{c\bar x+d(1-\bar x)}$, then $x(t)\equiv\bar x$, $p(t)=p_0e^{\bar\lambda t}$ with $p_0>0$ is a solution (with the matching initial history). Thus the interior stationary frequencies in the domain of $F$ are the zeros of $F$ in $(0,1)$; the population grows exponentially when $\bar\lambda>0$ and dies out when $\bar\lambda<0$. In contrast with the undelayed (or equal-delay) case, where for $d<b<a<c$ the interior rest point is the mixed Nash equilibrium $x^*=(b-d)/(b-d+c-a)$, the zeros of $F$ depend on the delays and can change when a constant is added to a column of the payoff matrix.

**Example (Stag hunt).** For the payoff matrix $\begin{pmatrix} a & 0 \\ \beta a & \beta a\end{pmatrix}$ with $a>0$, $\beta\in(0,1)$, and for $\tau_D>0$, the stationary equation $F(\bar x)=0$ is solved explicitly by

$$\bar x=\left(\frac{\tau_D\,a\,\beta^{\tau_C/(\tau_C-\tau_D)}}{W_p\bigl(\tau_D\beta a e^{\tau_D}\bigr)}\right)^{(\tau_C-\tau_D)/\tau_D},$$

where $W_p$ is the principal branch of the Lambert $W$ function; this is an interior state when it lies in $(0,1)$. A positive growth rate at an interior state requires $a>1$.

## Remarks

Miękisz and Bodnar state no sign condition on the payoffs. Their Proposition 1 reads: "If the initial functions $\varphi_x$ and $\varphi_p$ are continuous on $[-\tau_M, 0)$ and non-negative, then there exists a unique non-negative solution of the system ((5), (7)) with initial conditions (8) well defined on the interval $[0, +\infty)$" (Section II.A). The statement takes the initial functions continuous on $[-\tau_M,0]$, where the initial conditions (8) are given, while Proposition 1 asks for continuity on $[-\tau_M,0)$. In their model $x$ is "the fraction of the population playing C", $x=p_C/p$, the frequency equation divides by $p(t)$, and the payoffs enter the update $p_i(t+\varepsilon)=(1-\varepsilon)p_i(t)+\varepsilon p_i(t-\tau_i)U_i(t-\tau_i)$ as offspring; the conditions $0\le\varphi_x\le 1$, $\varphi_p(0)>0$ and $a,b,c,d\ge 0$ of the statement make these presuppositions explicit. Without them the conclusion fails; see the Expansion.

Their Proposition 2 gives the solution $x(t)=\bar x$, $p(t)=p_0e^{\bar\lambda t}$ with $p_0$ unquantified (Section II.B); their $p$ is "the total number of players" (Section II.A). They define $F$ by (13), and study its zeros "in the interval (0, 1)" (Section II.B); its logarithm and real powers of $ax+b(1-x)$ and $cx+d(1-x)$ presuppose that both are positive.

They give the stag-hunt formula (17) with no condition on $\tau_D$ (Section III.A); the formula divides by $\tau_D$.

In the appendix (Subsection 1, General results for Snowdrift-type games) they write that "in contrary to the case without time delays or with equal delays (i.e. $\tau_C = \tau_D$), adding a constant to a column of a payoff matrix or multiplying the matrix by a constant, changes interior stationary states or even may change the number of interior stationary states". Read for every payoff matrix, this fails; see the Expansion.

## Expansion

The model comes from the discrete-time update $p_i(t+\varepsilon)=(1-\varepsilon)p_i(t)+\varepsilon p_i(t-\tau_i)U_i(t-\tau_i)$; dividing the update for $p_C$ by the one for $p$ and letting $\varepsilon\to0$ gives the frequency equation. Existence follows from the method of steps: on $[0,\tau_M]$ the delayed terms are known functions, the equation for $p$ is linear, and then the equation for $x$ is linear in $x(t)$. For a stationary state $x\equiv\bar x$ the equation for $p$ is a linear delay equation whose leading (real) eigenvalue solves $\lambda+1=\bar x\bar U_Ce^{-\lambda\tau_C}+(1-\bar x)\bar U_De^{-\lambda\tau_D}$; substituting $p=p_0e^{\lambda t}$ in the frequency equation gives $\bar U_Ce^{-\lambda\tau_C}=\bar U_De^{-\lambda\tau_D}$, so $\lambda=\ln(\bar U_C/\bar U_D)/(\tau_C-\tau_D)$, and inserting this back into the eigenvalue equation yields $F(\bar x)=0$.

Derived here, not stated in the source: the conditions of the well-posedness clause are needed. With $\varphi_p\equiv 0$ the population stays $0$ and the frequency equation divides by $0$. With $a=d=1$, $b=c=2$, $\tau_C=\tau_D=1$, $\varphi_x\equiv 10$ and $\varphi_p\equiv 1$, the history has $p_C=10$, $p_D=-9$, $U_C=-8$ and $U_D=11$, so $p'=-p-179$ and $p(t)=-179+180e^{-t}$ vanishes at $t=\ln(180/179)<1$. With $a=b=c=d=-1$, $\tau_C=\tau_D=1$, $\varphi_x\equiv 1/2$ and $\varphi_p\equiv 1$, $p'=-p-1$ and $p(t)=-1+2e^{-t}$ vanishes at $t=\ln 2$. Under the stated conditions the method of steps gives $p(t)\ge\varphi_p(0)e^{-t}>0$, since the delayed terms of the equation for $p$ are non-negative, and $x$ stays in $[0,1]$, since $x'\ge 0$ where $x=0$ and $x'\le 0$ where $x=1$. With $p_0=0$ the functions of Proposition 2 are not a solution, the frequency equation then dividing by $0$. At $\tau_D=0$ the stag-hunt formula is undefined, while $F(x)=\tau_C^{-1}\ln(x/\beta)+1-\beta a$ has the zero $\beta e^{\tau_C(\beta a-1)}$. Adding a constant to a column can leave the zeros of $F$ unchanged: for $a=b=c=d=2$, $\tau_C=1$ and $\tau_D=2$, $F\equiv -1$, and after adding $1$ to the first column $F(x)=-1-x$, so neither has a zero in $[0,1]$. In the source's Snowdrift game $\begin{pmatrix}4&3\\5&0\end{pmatrix}$ (Section III.B, Example 1) with $\tau_C=1$, $\tau_D=2$, $F<0$ on $(0,1]$, and also after adding $1$ to the first column or doubling the matrix: there $F(x)=\ln\bigl(U_D/U_C\bigr)+1-U_C^2/U_D$ with $U_C,U_D$ the average payoffs at $x$, $U_D/U_C$ increases and $U_C^2/U_D$ decreases on $(0,1]$, so $F$ is at most its value at $x=1$, which is $\ln(5/4)+1-16/5$, $\ln(6/5)+1-25/6$ and $\ln(5/4)+1-32/5$ for the three matrices, all negative. It can also change them: for $a=3e$, $b=e$, $c=1$, $d=3$, $\tau_C=1$ and $\tau_D=0$, $F(1/2)=0$, and after adding $2$ to the first column $F(1/2)=\ln\frac{2e+1}{3}-2\neq 0$.

## Depends on

- [Rest points in the interior are equalizers](../../../replicator-dynamics-and-evolutionary-stability/replicator-dynamics/is-rest-point-iff.md)

## Proof depends on

- [Principal-branch preimages of the Lambert map](../../../../../Analysis/special-functions/elementary-transcendental-functions/lambert-w-function/exists-unique-lambert-map-preimage.md)

## Sources

- J. Miękisz and M. Bodnar, *Evolution of populations with strategy-dependent time delays*, Phys. Rev. E 103 (2021), 012414, <https://doi.org/10.1103/PhysRevE.103.012414>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:2102.03823v1.
- J. Miękisz and M. Bodnar, *Evolution of populations with strategy-dependent time delays*, arXiv:2102.03823v1 (2021), Section II.A (Proposition 1), Section II.B (Proposition 2), Section III.A (stag-hunt formula), Section III.B (Snowdrift game, Example 1) and Appendix, Subsection 1, <https://doi.org/10.48550/arXiv.2102.03823>.
