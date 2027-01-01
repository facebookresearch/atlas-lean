# Chambers-Chung-Fare directional distance duality

The directional technology distance function and the profit function are conjugate dual. Normalized profit loss, the Nerlovian measure of profit inefficiency, splits exactly into a technical part given by the distance function and a nonnegative allocative remainder.

**Setting.** Let $T\subseteq\mathbb{R}^n_+\times\mathbb{R}^m_+$ be nonempty, closed, convex and freely disposable, with profit function $\Pi(w,p)=\sup\{p\cdot y-w\cdot x:(x,y)\in T\}$ for prices $(w,p)\in\mathbb{R}^n_+\times\mathbb{R}^m_+$. Fix a direction $g=(g_x,g_y)\ge 0$ and restrict to prices with $p\cdot g_y+w\cdot g_x>0$. Let $\vec D_T$ be the directional distance function.

**Theorem (Chambers, Chung and Fare 1998).** When $\Pi(w,p)<\infty$,

$$
\Pi(w,p)=\sup_{(x,y)}\big\{p\cdot y-w\cdot x+\vec D_T(x,y;g)\,(p\cdot g_y+w\cdot g_x)\big\},
$$

$$
\vec D_T(x,y;g)=\inf_{(w,p)}\left\{\frac{\Pi(w,p)-(p\cdot y-w\cdot x)}{p\cdot g_y+w\cdot g_x}\right\}\quad\text{for }(x,y)\in T.
$$

Consequently, for $(x,y)\in T$ the Nerlovian profit inefficiency decomposes as

$$
\frac{\Pi(w,p)-(p\cdot y-w\cdot x)}{p\cdot g_y+w\cdot g_x}=\vec D_T(x,y;g)+AE(x,y;w,p),
$$

with allocative inefficiency $AE\ge 0$.

## Expansion

- For any feasible plan, moving along $g$ by $\vec D_T$ stays in $T$, giving the Mahler-type inequality $\Pi\ge p\cdot y-w\cdot x+\vec D_T\,(p\cdot g_y+w\cdot g_x)$.
- Equality in the first formula comes from a sequence of feasible plans whose profit tends to $\Pi(w,p)$; there $\vec D_T\ge0$. A profit-maximizing plan need not exist.
- The second formula follows from convexity and free disposal by separating a plan translated slightly beyond $\vec D_T$ from $T$ with a nonnegative price vector.
- Defining $AE$ as the gap in the inequality gives the decomposition and $AE\ge 0$.

## Depends on

- [Directional technology distance function](directional-distance-function.md)

## Proof depends on

- [McFadden profit function duality](mcfadden-profit-function-duality.md)

## Sources

- Chambers, Chung and Fare (1998), Profit, directional distance functions, and Nerlovian efficiency, Journal of Optimization Theory and Applications 98(2), 351-364: [doi:10.1023/a:1022637501082](https://doi.org/10.1023/a:1022637501082)
