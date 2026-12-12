# an der Heiden-Mackey explicit periodic solution for step negative feedback

For the blood-cell production equation $x'=-\alpha x+c\,H(\theta-x(t-\tau))$ with step negative feedback there is an explicit periodic solution, and every solution that crosses $\theta$ upward after a delay interval below $\theta$ coincides with it from then on.

Let $\alpha,c,\tau>0$ and $0<\theta<c/\alpha$. A solution of

$$
x'(t)=-\alpha x(t)+c\,H\bigl(\theta-x(t-\tau)\bigr),
$$

where $H(s)=1$ for $s>0$, $H(s)=0$ for $s<0$ and $H(0)$ is arbitrary, is a continuous function, locally absolutely continuous for $t\ge0$, satisfying the equation for almost every $t\ge0$. Put $x_\tau=c/\alpha-(c/\alpha-\theta)e^{-\alpha\tau}$, $t_1=\tau+\alpha^{-1}\ln(x_\tau/\theta)$ and $T=t_1+\tau+\alpha^{-1}\ln\bigl((c/\alpha-\theta e^{-\alpha\tau})/(c/\alpha-\theta)\bigr)$.

**Theorem (an der Heiden and Mackey, 1982).** Under the hypotheses above there is a $T$-periodic solution $p$ that rises from $\theta$ to $x_\tau$ on $[0,\tau]$, decays to $\theta$ at $t_1$ and to $\theta e^{-\alpha\tau}$ at $t_1+\tau$, and rises back to $\theta$ at $T$; along it $p(t-\tau)=\theta$ only at isolated times, so it does not depend on the value $H(0)$. If a solution satisfies $x(t_0)=\theta$ and $x<\theta$ on $(t_0-\tau,t_0)$, then $x(t)=p(t-t_0)$ for all $t\ge t_0$.

## Depends on

None.

## Proof depends on

- [Variation of constants on a compact interval](../../../../Analysis/ordinary-differential-equations/variation-of-constants-on-a-compact-interval.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Production-destruction delay equation with step negative feedback, its solutions as continuous locally absolutely continuous functions satisfying the equation almost everywhere, and the method of steps
2. Explicit exponential segments on each interval of constant delayed forcing and the construction of the slowly oscillating periodic solution with its switching times
3. Locking: a solution with an up-crossing preceded by a delay interval below threshold coincides with the periodic solution thereafter

## Sources

- [U. an der Heiden and M. C. Mackey, *The dynamics of production and destruction: analytic insight into complex behavior*, J. Math. Biol. 16 (1982), 75-101](https://doi.org/10.1007/BF00275162)
