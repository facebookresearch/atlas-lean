# Stag-hunt positive growth requires a > 1

This page concerns the delayed replicator system for a stag-hunt game whose two strategies have unequal offspring delays. It asks which payoffs allow an interior stationary frequency at which the population grows.

Consider the replicator dynamics with strategy-dependent time delays of [Zeros of F give stationary frequencies](zeros-of-f-give-stationary-frequencies.md): a symmetric two-player game with strategies $C$ and $D$ and payoff matrix $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ ($a,b$ are the payoffs of $C$ against $C,D$; $c,d$ those of $D$), in which offspring of a $C$- (resp. $D$-) player appear $\tau_C\ge 0$ (resp. $\tau_D\ge 0$) time units after the game that produced them, with $\tau_C\neq\tau_D$. For $x\in[0,1]$ with $ax+b(1-x)>0$ and $cx+d(1-x)>0$ let

$$F(x)=\frac{1}{\tau_C-\tau_D}\ln\frac{ax+b(1-x)}{cx+d(1-x)}+1-\frac{\bigl(cx+d(1-x)\bigr)^{\tau_C/(\tau_C-\tau_D)}}{\bigl(ax+b(1-x)\bigr)^{\tau_D/(\tau_C-\tau_D)}}.$$

An interior state is a zero $\bar x$ of $F$ in $(0,1)$. At such a zero, with $\bar\lambda=\frac{1}{\tau_C-\tau_D}\ln\frac{a\bar x+b(1-\bar x)}{c\bar x+d(1-\bar x)}$, the system has the solution $x(t)\equiv\bar x$, $p(t)=p_0e^{\bar\lambda t}$, where $x$ is the frequency of $C$, $p$ is the total number of players and $p_0>0$. The number $\bar\lambda$ is the growth rate at $\bar x$: the population grows exponentially when $\bar\lambda>0$.

**Theorem.** Consider the payoff matrix $\begin{pmatrix} a & 0 \\ \beta a & \beta a\end{pmatrix}$ with $a>0$ and $\beta\in(0,1)$. A positive growth rate at an interior state requires $a>1$.

## Depends on

- [Zeros of F give stationary frequencies](zeros-of-f-give-stationary-frequencies.md)

## Proof depends on

None.

## Sources

- J. Miękisz and M. Bodnar, *Evolution of populations with strategy-dependent time delays*, Phys. Rev. E 103 (2021), 012414, <https://doi.org/10.1103/PhysRevE.103.012414>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:2102.03823v1.
- J. Miękisz and M. Bodnar, *Evolution of populations with strategy-dependent time delays*, arXiv:2102.03823v1 (2021), Section III.A (inequality (16)), <https://doi.org/10.48550/arXiv.2102.03823>.
