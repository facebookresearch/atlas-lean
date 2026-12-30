# The complex rises once and then decreases

Let $k_1>0$, $k_b\ge0$, $k_2>0$, let $K_M=(k_b+k_2)/k_1$ be the [Michaelis constant](michaelis-constant.md), and let $(s,c,e,p)$ be a [solution](is-solution.md) of the Michaelis–Menten mass-action system with $s(0)=s_0>0$, $c(0)=0$ and $e(0)=e_0>0$. Write $q(x)=e_0x/(K_M+x)$ for the [quasi-steady-state complex](qss-complex.md). Then:

1. $0<s(t)<s_0$ and $0<c(t)<q(s_0)$ for all $t>0$, and $|s'(t)|\le k_1e_0s_0$ for all $t\ge0$;
2. there is a $t_*>0$ with $c'>0$ on $[0,t_*)$, $c'(t_*)=0$ and $c'<0$ on $(t_*,\infty)$;
3. $\int_0^\infty|c'(t)|\,dt\le2q(s_0)$ and $\int_0^\infty|c(t)-q(s(t))|\,dt\le\dfrac{2\,q(s_0)}{k_b+k_2}$.

So the total deviation of the complex from its quasi-steady value over all times is finite and proportional to the amount of enzyme.

## Depends on

- [Solution of the Michaelis–Menten mass-action system](is-solution.md)
- [Quasi-steady-state value of the complex](qss-complex.md)
- [Michaelis constant](michaelis-constant.md)

## Proof depends on

- [Enzyme conservation](enzyme-conservation.md) and [mass conservation](substrate-conservation.md)
- [With s₀ > 0 and c₀, e₀ ≥ 0, the substrate stays positive](substrate-pos.md)
- [With s₀ > 0 and c₀, e₀ ≥ 0, the complex stays nonnegative](complex-nonneg.md)

## Expansion

The proof writes $c'=-k_1(K_M+s)(c-q(s))$ and shows that $c''<0$ at every zero of $c'$. A source check looks for the statement in the cited article.

## Sources

- L. A. Segel and M. Slemrod, [*The Quasi-Steady-State Assumption: A Case Study in Perturbation*](https://doi.org/10.1137/1031091), *SIAM Review* 31 (1989), no. 3, pp. 446–477 (not read; unverified), for the initial layer and the later phase of the reaction, as background.

The statement in this form and its proof are derived here.
