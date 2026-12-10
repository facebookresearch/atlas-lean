# Hörmander's condition gives a kernel minorant

This page concerns switching PDMPs restricted to a stochastic attractor. It asks how to check, at a point of the attractor, the local lower bound on the kernel (condition (b) of the stability-or-sweeping theorem) from the Lie brackets of the vector fields of the flows.

**Switching flows.** Let $G$ be an open subset of $\mathbb R^d$ and $I = \{1,\dots,k\}$. Consider a PDMP on $G \times I$ that follows $x' = g_i(x)$ in state $i$ and switches $i \to j$ at rates $q_{ji}(x)$. Let $\pi^i_t$ be the flow of $x' = g_i(x)$, and let $\{P(t)\}_{t\ge0}$ be the stochastic semigroup of the densities of the process. A **stochastic attractor** is a measurable set $S \subset G$ with $\lim_{t\to\infty}\int_{S\times I}P(t)f(x,i)\,dx\,di = 1$ for every density $f$. Restrict the semigroup to $L^1(E,\mathcal B(E),m)$, where $E = S \times I$ and $m$ is the product of Lebesgue measure and counting measure. A **kernel** of the semigroup is a measurable $k(t,x,y) \ge 0$ with $P(t)f(x) \ge \int_E k(t,x,y)f(y)\,m(dy)$ for all densities $f$.

**Condition (b)** of [Stability or sweeping from compact sets](stability-or-sweeping-from-compact-sets.md) holds at $y_0$ if there are $\varepsilon > 0$, $t > 0$ and a measurable $\eta \ge 0$ with $\int\eta\,dm > 0$ and $k(t,x,y) \ge \eta(x)$ for all $x \in E$ and all $y$ in the open ball $B(y_0,\varepsilon)$ with center $y_0$ and radius $\varepsilon$. A point $y$ is **reachable** from $y_0$ if $y = \pi^{i_n}_{t_n}\circ\cdots\circ\pi^{i_1}_{t_1}(y_0)$ for some $n\in\mathbb N$, $(i_1,\dots,i_n)\in I^n$ and $(t_1,\dots,t_n)\in(0,\infty)^n$. For vector fields $a, b$ on $\mathbb R^d$, the **Lie bracket** $[a,b]$ is the vector field with $[a,b]_j(x) = \sum_{l=1}^d\big(a_l(x)\frac{\partial b_j}{\partial x_l}(x) - b_l(x)\frac{\partial a_j}{\partial x_l}(x)\big)$.

**Lemma.** Let $y_0 \in S$. Then condition (b) holds at $y_0$ if, at some point reachable from $y_0$, all $q_{ij} > 0$ and the vectors $g_2 - g_1, \dots, g_k - g_1,\ [g_i,g_j],\ [g_i,[g_j,g_l]],\ \dots$ (for all $1 \le i,j,l \le k$, and the higher brackets) span $\mathbb R^d$ (Hörmander's condition).

## Expansion

For switching dynamics, the lower bound in (b) comes from the fact that, under Hörmander's condition, the map from switching times to positions is a submersion, so the law of the position after several switches has a density bounded below near the target point.

## Sources

- Ryszard Rudnicki, Marta Tyran-Kamińska, "Piecewise Deterministic Markov Processes in Biological Models", in Springer Proceedings in Mathematics & Statistics (2015), 235–255, <https://doi.org/10.1007/978-3-319-12145-1_15>. Published version of arXiv:1512.02093, cited next; locators there refer to the arXiv version.
- Ryszard Rudnicki, Marta Tyran-Kamińska, "Piecewise deterministic Markov processes in biological models", arXiv (2015). Section 4 "Long time behavior", paragraph on Lie brackets and Hörmander's condition. <https://doi.org/10.48550/arXiv.1512.02093>
