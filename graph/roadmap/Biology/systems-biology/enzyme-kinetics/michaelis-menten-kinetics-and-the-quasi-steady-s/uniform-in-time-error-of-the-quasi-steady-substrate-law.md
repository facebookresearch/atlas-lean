# Uniform-in-time error of the quasi-steady substrate law

Let $k_1>0$, $k_b\ge0$, $k_2>0$ and $K_M=(k_b+k_2)/k_1$. Let $(s,c,e,p)$ be a [solution](is-solution.md) of the Michaelis–Menten mass-action system with $s(0)=s_0>0$, $c(0)=0$, $e(0)=e_0>0$ and $p(0)=0$, and let $\bar S$ be the solution of the reduced equation $\bar S'(\tau)=-k_2\bar S(\tau)/(K_M+\bar S(\tau))$, $\tau\ge0$, with $\bar S(0)=s_0$. Put $m=s_0/(K_M+s_0)$ and $\bar c(\tau)=\bar S(\tau)/(K_M+\bar S(\tau))$. For all $t\ge0$, with $\tau=e_0t$:

1. $|s(t)-\bar S(\tau)|\le\dfrac{e_0}{K_M}\Bigl(\dfrac{2k_2m}{k_1}+s_0\Bigr)+e_0m\le\dfrac{4\,e_0s_0}{K_M}$;
2. $|p(t)-(s_0-\bar S(\tau))|\le\dfrac{e_0}{K_M}\Bigl(\dfrac{2k_2m}{k_1}+s_0\Bigr)\le\dfrac{3\,e_0s_0}{K_M}$;
3. $\Bigl|\dfrac{c(t)}{e_0}-\bar c(\tau)\Bigr|\le m\,e^{-(k_b+k_2)t}+\dfrac{5\,e_0s_0}{K_M^2}$;
4. $\Bigl|\dfrac{c(t)}{e_0}-\bar c(\tau)+m\,e^{-(k_1s_0+k_b+k_2)t}\Bigr|\le e_0\Bigl(\dfrac1{K_M+s_0}+\dfrac{5s_0}{K_M^2}\Bigr)$.

The constants do not depend on the time. The bounds are useful if $e_0$ is small compared with $K_M$. In item 4 the exponential term is the difference between the [fast transient](fast-transient.md) with the substrate frozen at $s_0$ and its limit $m$, so the initial layer is included to first order.

## Depends on

- [Solution of the Michaelis–Menten mass-action system](is-solution.md)
- [For K > 0 a positive reduced solution passes through every s₀ > 0](exists-reduced-solution.md)
- [Fast transient of the complex with frozen substrate](fast-transient.md)

## Proof depends on

- [The complex rises once and then decreases](the-complex-rises-once-and-then-decreases.md), for the integral of the deviation from the quasi-steady value
- [Mass conservation](substrate-conservation.md)
- [Variation of constants for time-varying linear systems](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md), for a scalar linear equation with a variable coefficient in items 3 and 4

## Related results

- [Standard data: slow-time substrate error at most C ε for 0 ≤ τ ≤ T](abs-substrate-sub-reduced-le-mul.md): a bound of the same order on a window $[0,T]$, with a constant that grows linearly in $T$
- [For s₀ > 0, c₀, e₀ ≥ 0, c nears the QSS manifold past an initial layer](abs-complex-sub-qss-le.md): the distance of the complex from the quasi-steady value at the exact substrate

## Expansion

The proof compares $s+c$, which changes only by product formation, with $\bar S$. The rate $x\mapsto k_2x/(K_M+x)$ is increasing, so an error is not amplified, and the deviation of the complex has a finite integral. A source check compares the estimates with those of the cited article.

## Sources

- L. A. Segel and M. Slemrod, [*The Quasi-Steady-State Assumption: A Case Study in Perturbation*](https://doi.org/10.1137/1031091), *SIAM Review* 31 (1989), no. 3, pp. 446–477 (not read; unverified), for error estimates of the quasi-steady-state assumption, as background.

The estimates and their proofs are derived here.
