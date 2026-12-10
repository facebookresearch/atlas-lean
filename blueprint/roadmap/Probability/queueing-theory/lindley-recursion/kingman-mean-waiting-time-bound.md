# Kingman's mean waiting-time bound

Let the interarrival times $U_n$ and the service times $V_n$ in a GI/G/1 queue form two independent i.i.d. sequences of nonnegative random variables. Write $U,V$ for independent draws from the two laws. Suppose both have finite second moments and $d=E[U]-E[V]>0$. The [stationary waiting time](stationary-law-of-the-lindley-recursion.md) $W$ satisfies

$$
E[W]\le \frac{\operatorname{Var}(U)+\operatorname{Var}(V)}{2d}.
$$

Both sides are in units of time. For $E[V]>0$, put $\mu=E[U]$, $\rho=E[V]/\mu$, $c_a^2=\operatorname{Var}(U)/\mu^2$ and $c_s^2=\operatorname{Var}(V)/E[V]^2$. Measuring time in units of $\mu$ gives $E[W]/\mu\le(c_a^2+\rho^2 c_s^2)/(2(1-\rho))$. In particular this bounds $E[W]$ itself when $E[U]=1$. If $E[V]=0$, service is zero almost surely and the stationary wait is zero; no service coefficient of variation is needed.

## Proof

Take a finite $W\ge 0$ with the stationary law, independent of the next increment $X=V-U$. Write $z^+=\max(z,0)$ and $z^-=(-z)^+$. Then $W'=(W+X)^+$ has the same law as $W$. The unused time $I=(W+X)^-$ satisfies $W'-I=W+X$, $W'I=0$ and $0\le I\le X^-$.

First establish $E[W]<\infty$. For $a>0$ let $H_a(t)=2\int_0^t\min(a,u^+)\,du$. It vanishes for $t\le0$. Its derivative is bounded by $2a$ and is $2$-Lipschitz, so $H_a$ is $2a$-Lipschitz. Integrating the derivative along the segment from $w$ to $w+x$ bounds the absolute first-order remainder by $\int_0^1 2s x^2\,ds=x^2$. Thus for $w\ge0$,

$$
H_a(w+x)-H_a(w)\le 2\min(w,a)x+x^2.
$$

Stationarity gives zero expected difference for $H_a(W')\wedge M$ and $H_a(W)\wedge M$, where $s\wedge t=\min(s,t)$. Since $H_a(W')=H_a(W+X)$ and truncation is $1$-Lipschitz, the absolute difference is at most $2a|X|$, which is integrable. Dominated convergence on the **difference** as $M\to\infty$ (equivalently on its positive and negative parts) gives $E[H_a(W')-H_a(W)]=0$. Taking expectations in the inequality and using independence and $E[X]=-d$ yields $2d E[W\wedge a]\le E[X^2]$. Monotone convergence as $a\to\infty$ gives the required finite first moment.

Now $E[W'-W]=0$, so $E[I]=d$. Also $|W'-W|\le|X|$, hence $|W'^2-W^2|\le 2W|X|+X^2$. This bound is integrable because $E[W|X|]=E[W]E[|X|]<\infty$. The bounded variables $W'^2\wedge M$ and $W^2\wedge M$ have the same expectation; their difference obeys the same integrable bound. Dominated convergence gives $E[W'^2-W^2]=0$, without subtracting the expectations of two unbounded squares.

Squaring $W'-I=W+X$ and using $W'I=0$ gives $W'^2-W^2=2WX+X^2-I^2$. Every term on the right is integrable, since $I\le X^-$. Taking expectations and using $E[I]=-E[X]=d$ gives

$$
2d E[W]=E[X^2]-E[I^2]=\operatorname{Var}(X)-\operatorname{Var}(I).
$$

Dropping the nonnegative idle-time variance and using independence of $U$ and $V$ proves the bound. Substituting the definitions of $\mu,\rho,c_a^2,c_s^2$ gives the normalized form.

## Depends on

- [The stationary law of Lindley's recursion](stationary-law-of-the-lindley-recursion.md)

## Proof depends on

- [Dominated convergence for nonnegative functions](../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Monotone convergence](../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)

## Sources

- J. F. C. Kingman, “Some inequalities for the queue GI/G/1”, *Biometrika* **49** (1962), 315–324 (the waiting-time bound).
- Y. Chen and W. Whitt, “Algorithms for the upper bound mean waiting time in the GI/GI/1 queue”, *Queueing Systems* (2020), [§2.2, equation (2.6)](https://doi.org/10.1007/s11134-020-09649-9) (the bound in normalized units).
