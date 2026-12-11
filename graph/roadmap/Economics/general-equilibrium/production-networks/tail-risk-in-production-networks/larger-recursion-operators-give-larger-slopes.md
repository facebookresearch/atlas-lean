# Larger recursion operators give larger slopes

Take two economies as in [the tail-network recursion has a unique solution](tail-network-recursion-has-a-unique-solution.md) with the same $N$ and the same $\alpha$, and let $f$ and $f'$ be their operators and $\varphi(\theta)$ and $\varphi'(\theta)$ the solutions of their recursions. Order vectors coordinatewise.

**Theorem.** If $f'(\psi) \ge f(\psi)$ for every $\psi \in \mathbb{R}^N$, then $\varphi'(\theta) \ge \varphi(\theta)$ for every $\theta \in \mathbb{R}^N$.

**Proof.** Fix $\theta$ and let $T'(\psi) = -\theta + \alpha f'(\psi)$. Each coordinate of $f'$ is a maximum or a minimum over a set of coordinates, or a combination with nonnegative weights, so $\psi \le \psi'$ implies $f'(\psi) \le f'(\psi')$; since $\alpha \ge 0$, $T'$ is monotone too. Put $\psi_0 = \varphi(\theta)$ and $\psi_{n+1} = T'(\psi_n)$. Then

$$\psi_1 = -\theta + \alpha f'(\varphi(\theta)) \ge -\theta + \alpha f(\varphi(\theta)) = \psi_0,$$

and if $\psi_n \ge \psi_{n-1}$ then $\psi_{n+1} = T'(\psi_n) \ge T'(\psi_{n-1}) = \psi_n$, so $\psi_n \ge \psi_0$ for all $n$. The proof of [the tail-network recursion has a unique solution](tail-network-recursion-has-a-unique-solution.md) gives

$$\|\psi_n - \varphi'(\theta)\|_\infty = \|T'^n\psi_0 - T'^n\varphi'(\theta)\|_\infty \le \alpha^n\|\psi_0 - \varphi'(\theta)\|_\infty,$$

so $\psi_n \to \varphi'(\theta)$, and the limit keeps the inequality $\psi_n \ge \varphi(\theta)$. ∎

## Depends on

- [The tail-network recursion has a unique solution](tail-network-recursion-has-a-unique-solution.md)

## Proof depends on

- [The tail-network recursion has a unique solution](tail-network-recursion-has-a-unique-solution.md)

## Sources

- I. Dew-Becker, "Tail risk in production networks", *Econometrica* 91(6):2089–2123, 2023, <https://doi.org/10.3982/ECTA21064>: Appendix A.2, the comparison (47)–(48) of the maps $T^0$, $T^1$ and $T^2$ and their fixed points. Locators are to the published article: page 2118.
