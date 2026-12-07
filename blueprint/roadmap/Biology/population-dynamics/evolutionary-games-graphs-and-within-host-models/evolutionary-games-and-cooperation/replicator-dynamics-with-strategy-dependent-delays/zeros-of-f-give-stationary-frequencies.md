# Zeros of F give stationary frequencies

This page concerns the delayed replicator system of a symmetric two-strategy game whose two strategies have unequal offspring delays. It asks which constant frequencies of $C$, together with a suitable population size, solve the system, and how they relate to the mixed equilibrium of the undelayed game.

Consider a symmetric two-player game with strategies $C$ and $D$ and payoff matrix $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ ($a,b$ are the payoffs of $C$ against $C,D$; $c,d$ those of $D$). Let $p_C(t),p_D(t)\ge 0$ be the numbers of $C$- and $D$-players, $p=p_C+p_D$, and $x=p_C/p$. The average payoffs are $U_C(t)=a x(t)+b(1-x(t))$ and $U_D(t)=c x(t)+d(1-x(t))$. Individuals die at rate $1$ and offspring of a $C$- (resp. $D$-) player appear $\tau_C\ge 0$ (resp. $\tau_D\ge 0$) time units after the game that produced them, so that

$$\frac{dp_i}{dt}=-p_i(t)+p_i(t-\tau_i)\,U_i(t-\tau_i),\qquad i=C,D.$$

The frequency $x$ then satisfies the non-closed equation

$$\frac{dx}{dt}=\frac{x(t-\tau_C)p(t-\tau_C)U_C(t-\tau_C)\bigl(1-x(t)\bigr)-\bigl(1-x(t-\tau_D)\bigr)p(t-\tau_D)U_D(t-\tau_D)\,x(t)}{p(t)},$$

coupled with $\frac{dp}{dt}=-p(t)+p_C(t-\tau_C)U_C(t-\tau_C)+p_D(t-\tau_D)U_D(t-\tau_D)$, with initial data $x=\varphi_x$, $p=\varphi_p$ on $[-\tau_M,0]$, $\tau_M=\max\{\tau_C,\tau_D\}$.

An interior stationary frequency is a frequency $\bar x\in(0,1)$ such that $x(t)=\bar x$ for all $t\ge 0$ and for some suitably chosen function $p(t)$. Assume $\tau_C\neq\tau_D$ and define, for $x\in[0,1]$ with $ax+b(1-x)>0$ and $cx+d(1-x)>0$,

$$F(x)=\frac{1}{\tau_C-\tau_D}\ln\frac{ax+b(1-x)}{cx+d(1-x)}+1-\frac{\bigl(cx+d(1-x)\bigr)^{\tau_C/(\tau_C-\tau_D)}}{\bigl(ax+b(1-x)\bigr)^{\tau_D/(\tau_C-\tau_D)}}.$$

For a frequency $\bar x$, a number $\bar\lambda$ and a constant $p_0>0$, the matching initial history is $\varphi_x(t)=\bar x$, $\varphi_p(t)=p_0e^{\bar\lambda t}$ for $t\in[-\tau_M,0]$.

**Theorem.** If $F(\bar x)=0$ and $\bar\lambda=\frac{1}{\tau_C-\tau_D}\ln\frac{a\bar x+b(1-\bar x)}{c\bar x+d(1-\bar x)}$, then $x(t)\equiv\bar x$, $p(t)=p_0e^{\bar\lambda t}$ with $p_0>0$ is a solution (with the matching initial history). Thus the interior stationary frequencies in the domain of $F$ are the zeros of $F$ in $(0,1)$; the population grows exponentially when $\bar\lambda>0$ and dies out when $\bar\lambda<0$.

In contrast with the undelayed (or equal-delay) case, where for $d<b<a<c$ the interior rest point is the mixed Nash equilibrium $x^*=(b-d)/(b-d+c-a)$, the zeros of $F$ depend on the delays and can change when a constant is added to a column of the payoff matrix.

## Remarks

Their Proposition 2 gives the solution $x(t)=\bar x$, $p(t)=p_0e^{\bar\lambda t}$ with $p_0$ unquantified (Section II.B); their $p$ is "the total number of players" (Section II.A). They define $F$ by (13), and study its zeros "in the interval (0, 1)" (Section II.B); its logarithm and real powers of $ax+b(1-x)$ and $cx+d(1-x)$ presuppose that both are positive.

In the appendix (Subsection 1, General results for Snowdrift-type games) they write that "in contrary to the case without time delays or with equal delays (i.e. $\tau_C = \tau_D$), adding a constant to a column of a payoff matrix or multiplying the matrix by a constant, changes interior stationary states or even may change the number of interior stationary states". Read for every payoff matrix, this fails; see the Expansion.

## Expansion

For a stationary state $x\equiv\bar x$, with $\bar U_C=a\bar x+b(1-\bar x)$ and $\bar U_D=c\bar x+d(1-\bar x)$, the equation for $p$ is a linear delay equation whose leading (real) eigenvalue solves $\lambda+1=\bar x\bar U_Ce^{-\lambda\tau_C}+(1-\bar x)\bar U_De^{-\lambda\tau_D}$; substituting $p=p_0e^{\lambda t}$ in the frequency equation gives $\bar U_Ce^{-\lambda\tau_C}=\bar U_De^{-\lambda\tau_D}$, so $\lambda=\ln(\bar U_C/\bar U_D)/(\tau_C-\tau_D)$, and inserting this back into the eigenvalue equation yields $F(\bar x)=0$.

Derived here, not stated in the source: with $p_0=0$ the functions of Proposition 2 are not a solution, the frequency equation then dividing by $0$. Adding a constant to a column can leave the zeros of $F$ unchanged: for $a=b=c=d=2$, $\tau_C=1$ and $\tau_D=2$, $F\equiv -1$, and after adding $1$ to the first column $F(x)=-1-x$, so neither has a zero in $[0,1]$. In the source's Snowdrift game $\begin{pmatrix}4&3\\5&0\end{pmatrix}$ (Section III.B, Example 1) with $\tau_C=1$, $\tau_D=2$, $F<0$ on $(0,1]$, and also after adding $1$ to the first column or doubling the matrix: there $F(x)=\ln\bigl(U_D/U_C\bigr)+1-U_C^2/U_D$ with $U_C,U_D$ the average payoffs at $x$, $U_D/U_C$ increases and $U_C^2/U_D$ decreases on $(0,1]$, so $F$ is at most its value at $x=1$, which is $\ln(5/4)+1-16/5$, $\ln(6/5)+1-25/6$ and $\ln(5/4)+1-32/5$ for the three matrices, all negative. It can also change them: for $a=3e$, $b=e$, $c=1$, $d=3$, $\tau_C=1$ and $\tau_D=0$, $F(1/2)=0$, and after adding $2$ to the first column $F(1/2)=\ln\frac{2e+1}{3}-2\neq 0$.

## Depends on

- [Rest points in the interior are equalizers](../../../replicator-dynamics/is-rest-point-iff.md)

## Proof depends on

None.

## Sources

- J. Miękisz and M. Bodnar, *Evolution of populations with strategy-dependent time delays*, Phys. Rev. E 103 (2021), 012414, <https://doi.org/10.1103/PhysRevE.103.012414>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:2102.03823v1.
- J. Miękisz and M. Bodnar, *Evolution of populations with strategy-dependent time delays*, arXiv:2102.03823v1 (2021), Section II.B (Proposition 2) and Appendix, Subsection 1, <https://doi.org/10.48550/arXiv.2102.03823>.
