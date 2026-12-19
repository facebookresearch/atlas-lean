# Faustmann-Samuelson optimal forest rotation theorem

The land value of an infinite sequence of forest rotations is maximized at an age where the value growth of the stand equals interest on the stand plus interest on the land; this rotation is shorter than the single-rotation optimum.

Let a stand planted on bare land have timber value $pf(T)$ at age $T \ge 0$, with price $p > 0$ and $f \in C^1$, $f(0) = 0$, $f' > 0$, $f'/f$ strictly decreasing on $(0, \infty)$ and $f(T)e^{-rT} \to 0$ as $T \to \infty$; each rotation starts with a planting cost $c > 0$, and the continuous discount rate is $r > 0$. Cutting at age $T$ forever gives the land expectation value

**Theorem (Faustmann, 1849; Samuelson, 1976).** $V(T) = (pf(T) - ce^{rT})/(e^{rT} - 1)$. If $V(T) > 0$ for some $T > 0$, then $V$ attains its maximum at some $T^* \in (0, \infty)$, and every maximizer satisfies the Faustmann–Pressler–Ohlin condition

$$
pf'(T^*) = r\,pf(T^*) + r\,V(T^*), \qquad \text{equivalently} \quad pf'(T^*) = \frac{r\bigl(pf(T^*) - c\bigr)}{1 - e^{-rT^*}}.
$$

Since $V(T^*) > 0$, $f'(T^*)/f(T^*) > r$, so $T^*$ is strictly shorter than the single-rotation (Fisher) age $T_F$ defined by $f'(T_F)/f(T_F) = r$, whenever $T_F$ exists.

## Depends on

None.

## Proof depends on

- [Closed form of the discounted geometric sum](../../../../../Analysis/sequences-and-series/convergence/discounted-geometric-sums/discounted-geometric-sum-eq.md)
- [Implicit function theorem](../../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Timber growth, discounting and the infinite-rotation land value as a discounted geometric sum.
2. Existence of an interior maximizer and the first-order condition.
3. Comparison with the single-rotation optimum using the decreasing relative growth rate.

## Sources

- [P. A. Samuelson, *Economics of forestry in an evolving society*, Economic Inquiry 14 (1976), 466-492](https://doi.org/10.1111/j.1465-7295.1976.tb00437.x)
