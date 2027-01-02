# Danskin's theorem for max functions

The pointwise maximum of a family of smooth functions over a compact index set is directionally differentiable, with directional derivative equal to the largest directional derivative among the maximizing indices. It is differentiable wherever the maximizer is unique.

**Setting.** Let $X$ be a nonempty compact metric space, $U\subseteq\mathbb{R}^k$ open, and $f:X\times U\to\mathbb{R}$ continuous, with gradient $\nabla_tf$ existing and continuous on $X\times U$. Put $V(t)=\max_{x\in X}f(x,t)$ and $X^*(t)=\operatorname{argmax}_{x\in X}f(x,t)$.

**Theorem (Danskin 1966).** For every $t\in U$ and $d\in\mathbb{R}^k$,

$$
V'(t;d)=\lim_{h\downarrow 0}\frac{V(t+hd)-V(t)}{h}=\max_{x\in X^*(t)}\nabla_tf(x,t)\cdot d .
$$

If $X^*(t)=\{x^*\}$, then $V$ is differentiable at $t$ with $\nabla V(t)=\nabla_tf(x^*,t)$.

## Expansion

- Lower bound: for $x\in X^*(t)$, $V(t+hd)-V(t)\ge f(x,t+hd)-f(x,t)$; divide by $h$ and let $h\downarrow 0$.
- Upper bound: choose $x_h\in X^*(t+hd)$; by compactness a subsequence converges to some $x\in X^*(t)$.
- The mean value theorem and uniform continuity of $\nabla_tf$ near $(x,t)$ bound the quotient by $\nabla_tf(x,t)\cdot d+o(1)$.
- With a unique maximizer the directional derivative is linear in $d$, and continuity of $\nabla_tf$ gives Fréchet differentiability.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Danskin (1966), The Theory of Max-Min, with Applications, SIAM Journal on Applied Mathematics 14, 641–664](https://doi.org/10.1137/0114053)
