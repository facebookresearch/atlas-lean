# Competitive decentralization of Ramsey–Cass–Koopmans optimal growth

The social planner's allocation in the discrete-time Ramsey–Cass–Koopmans model coincides with the competitive market equilibrium in which firms rent capital and labor at marginal products and households face a no-Ponzi-game borrowing condition.

Let $(f, u, \beta, \delta)$ be a [Ramsey–Cass–Koopmans economy](ramsey-cass-koopmans-economy.md) where aggregate output $F(K, L) = L f(K / L)$ exhibits constant returns to scale (with aggregate labor $L = 1$). In a decentralized competitive equilibrium with initial capital $k_0 > 0$:

- competitive firms rent capital at rate $r_t + \delta = f'(k_t)$ and hire labor at wage $w_t = f(k_t) - k_t f'(k_t)$;
- a representative household chooses $\{(c_t, a_{t+1})\}_{t=0}^{\infty}$ with $c_t > 0$ to maximize $\sum_{t=0}^{\infty} \beta^t u(c_t)$ subject to $a_{t+1} = (1 + r_t) a_t + w_t - c_t$, $a_0 = k_0$, and the no-Ponzi-game condition

    $$
    \liminf_{T \to \infty} \left(\prod_{s=1}^{T} \frac{1}{1 + r_s}\right) a_{T+1} \ge 0;
    $$

- asset markets clear: $a_t = k_t$ for all $t \ge 0$.

**Theorem (Stokey–Lucas–Prescott Section 2.3).** An interior feasible path $\{(c_t, k_{t+1})\}_{t=0}^{\infty}$ is optimal for the social planner if and only if there exist factor prices $\{(r_t, w_t)\}_{t=0}^{\infty}$ with $r_t = f'(k_t) - \delta$ and $w_t = f(k_t) - k_t f'(k_t)$ such that $\{(c_t, k_{t+1}, r_t, w_t)\}$ is a competitive equilibrium.

**Proof sketch.** By Euler's theorem under constant returns, $r_t k_t + w_t = f(k_t) - \delta k_t$, so the household budget constraint reduces to the aggregate resource constraint when $a_t = k_t$. The household Euler equation $u'(c_t) = \beta (1 + r_{t+1}) u'(c_{t+1})$ matches the planner's Euler equation, and the household's optimal terminal condition $\lim_{T \to \infty} \beta^T u'(c_T) k_{T+1} = 0$ matches the planner's transversality condition with binding no-Ponzi-game bound.

## Depends on

- [Ramsey–Cass–Koopmans neoclassical optimal growth model](ramsey-cass-koopmans-economy.md)
- [Ramsey Euler equation and the modified golden rule](ramsey-euler-equation-and-modified-golden-rule.md)

## Proof depends on

- [Ramsey–Cass–Koopmans neoclassical optimal growth model](ramsey-cass-koopmans-economy.md)
- [Ramsey Euler equation and the modified golden rule](ramsey-euler-equation-and-modified-golden-rule.md)
- [Euler equation and transversality condition for concave dynamic programs](../recursive-dynamic-programming/euler-equation-and-transversality.md)
- [Euler's identity under constant returns](../../../producer-theory/product-exhaustion-theorem/fderiv-apply-self-eq-of-constant-returns.md)

## Sources

- Nancy L. Stokey, Robert E. Lucas Jr., and Edward C. Prescott, *Recursive Methods in Economic Dynamics*, Harvard University Press, 1989, [doi:10.2307/j.ctvjnrt76](https://doi.org/10.2307/j.ctvjnrt76), Section 2.3 (Competitive Equilibrium Growth, pp. 18–26).
