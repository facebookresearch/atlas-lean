# Edlin-Shannon strict monotone comparative statics

If marginal returns strictly increase in a parameter and the initial optimum is interior, every optimum after a parameter increase is strictly larger. Interiority plus a first-order condition upgrades weak monotone comparative statics to strict monotonicity.

**Setting.** Let $X\subseteq\mathbb{R}$ be an interval, $T\subseteq\mathbb{R}$, and $f:X\times T\to\mathbb{R}$ with $f(\cdot,t)$ continuously differentiable for each $t$. Assume increasing marginal returns: $f_x(x,t'')>f_x(x,t')$ for all $x\in X$ and $t''>t'$.

**Theorem (Edlin and Shannon 1998).** Let $t'<t''$, let $x'$ maximize $f(\cdot,t')$ on $X$ with $x'$ in the interior of $X$, and let $x''$ maximize $f(\cdot,t'')$ on $X$. Then

$$
x''>x'.
$$

**Proof idea.** For $x<y$ in $X$, $[f(y,t'')-f(x,t'')]-[f(y,t')-f(x,t')]=\int_x^y(f_x(z,t'')-f_x(z,t'))\,dz>0$, so $f$ has strictly increasing differences and $x''\ge x'$ by the standard exchange argument. Interiority gives $f_x(x',t')=0$, hence $f_x(x',t'')>0$, so $x'$ is not optimal at $t''$ and $x''\ne x'$.

## Depends on

- [Interval dominance order](interval-dominance-order.md)

## Proof depends on

None.

## Sources

- [Edlin and Shannon (1998), Strict Monotonicity in Comparative Statics, Journal of Economic Theory 81, 201–219](https://doi.org/10.1006/jeth.1998.2405)
