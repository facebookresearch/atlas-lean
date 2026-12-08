# Speed convergence under fast-variable reduction

This page concerns a bistable system of two travelling-wave equations in which the second variable relaxes fast towards a linear function of the first. It asks how the wave speed of this system relates to the speed of the scalar equation that is obtained by eliminating the fast variable.

**Setting.** Let $\varepsilon > 0$ be a small parameter, let $a$ and $b \ne 0$ be constants, and let $f(u, v)$ be a function with $\partial f/\partial v > 0$. For profiles $u(x)$, $v(x)$ of one variable $x \in \mathbb{R}$ and a speed $c$, consider the travelling-wave system

$$
u'' + cu' + f(u,v) = 0, \qquad v'' + cv' + \varepsilon^{-1}(au - bv) = 0,
$$

and assume that it is bistable. Its wave speed $c_\varepsilon$ is the unique speed $c$ for which it has a monotonically decreasing wave solution between its equilibria. The formal limit $\varepsilon \to 0$ gives $v = \tfrac{a}{b}u$ and the scalar equation $u'' + cu' + f(u, \tfrac{a}{b}u) = 0$. Its wave speed is $c_0$.

**Theorem.** For the bistable system $u'' + cu' + f(u,v) = 0$, $v'' + cv' + \varepsilon^{-1}(au - bv) = 0$ with $\partial f/\partial v > 0$, the wave speed $c_\varepsilon$ converges as $\varepsilon \to 0$ to the speed $c_0$ of the scalar equation $u'' + cu' + f(u, \tfrac{a}{b}u) = 0$.

## Expansion

The speed convergence uses minimax estimates for the speed that are uniform in $\varepsilon$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Tatiana Galochkina, Anass Bouchnita, Polina Kurbatova and Vitaly Volpert, "Reaction-diffusion waves of blood coagulation", arXiv (2016), Section 4.1, Theorem 3, <https://doi.org/10.48550/arXiv.1604.07635>.
