# Stag-hunt stationary frequency via Lambert W

This page concerns the stationary frequencies of the delayed replicator system for a stag-hunt game whose two strategies have unequal offspring delays. It asks whether the stationary equation of this game can be solved in closed form.

Consider the replicator dynamics with strategy-dependent time delays of [Zeros of F give stationary frequencies](zeros-of-f-give-stationary-frequencies.md): a symmetric two-player game with strategies $C$ and $D$ and payoff matrix $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ ($a,b$ are the payoffs of $C$ against $C,D$; $c,d$ those of $D$), in which offspring of a $C$- (resp. $D$-) player appear $\tau_C\ge 0$ (resp. $\tau_D\ge 0$) time units after the game that produced them, with $\tau_C\neq\tau_D$. For $x\in[0,1]$ with $ax+b(1-x)>0$ and $cx+d(1-x)>0$ let

$$F(x)=\frac{1}{\tau_C-\tau_D}\ln\frac{ax+b(1-x)}{cx+d(1-x)}+1-\frac{\bigl(cx+d(1-x)\bigr)^{\tau_C/(\tau_C-\tau_D)}}{\bigl(ax+b(1-x)\bigr)^{\tau_D/(\tau_C-\tau_D)}}.$$

The stationary equation is $F(\bar x)=0$: its zeros $\bar x$ are the stationary frequencies of $C$, and an interior state is such a zero in $(0,1)$. The principal branch $W_p$ of the Lambert $W$ function is the branch of the relation $W_p(y)e^{W_p(y)}=y$, $y\ge -1/e$, with $W_p(y)\ge -1$.

**Theorem.** For the payoff matrix $\begin{pmatrix} a & 0 \\ \beta a & \beta a\end{pmatrix}$ with $a>0$, $\beta\in(0,1)$, and for $\tau_D>0$, the stationary equation $F(\bar x)=0$ is solved explicitly by
$$\bar x=\left(\frac{\tau_D\,a\,\beta^{\tau_C/(\tau_C-\tau_D)}}{W_p\bigl(\tau_D\beta a e^{\tau_D}\bigr)}\right)^{(\tau_C-\tau_D)/\tau_D},$$
where $W_p$ is the principal branch of the Lambert $W$ function; this is an interior state when it lies in $(0,1)$.

## Remarks

They give the stag-hunt formula (17) with no condition on $\tau_D$ (Section III.A); the formula divides by $\tau_D$.

## Expansion

Derived here, not stated in the source: at $\tau_D=0$ the stag-hunt formula is undefined, while $F(x)=\tau_C^{-1}\ln(x/\beta)+1-\beta a$ has the zero $\beta e^{\tau_C(\beta a-1)}$.

## Depends on

- [Zeros of F give stationary frequencies](zeros-of-f-give-stationary-frequencies.md)

## Proof depends on

- [Principal-branch preimages of the Lambert map](../../../../../Analysis/special-functions/elementary-transcendental-functions/lambert-w-function/exists-unique-lambert-map-preimage.md)

## Sources

- J. Miękisz and M. Bodnar, *Evolution of populations with strategy-dependent time delays*, Phys. Rev. E 103 (2021), 012414, <https://doi.org/10.1103/PhysRevE.103.012414>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:2102.03823v1.
- J. Miękisz and M. Bodnar, *Evolution of populations with strategy-dependent time delays*, arXiv:2102.03823v1 (2021), Section III.A (stag-hunt formula (17)), <https://doi.org/10.48550/arXiv.2102.03823>.
