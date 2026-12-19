# Convergence and residual bound for averaged iteration

Let $0<\theta<1$ and let $T:\mathbb R^n\to\mathbb R^n$ be $\theta$-averaged:
$T=(1-\theta)I+\theta N$, where $I$ is the identity and $N:\mathbb R^n\to\mathbb R^n$
satisfies $\|N(x)-N(y)\|\le\|x-y\|$ for all $x,y$ in the Euclidean norm. Suppose
$C=\{z:T(z)=z\}$ is nonempty, and write $d(x,C)=\inf_{z\in C}\|x-z\|$.

For every $x_0\in\mathbb R^n$, the sequence $x_{k+1}=T(x_k)$ converges to a point
of $C$. For each $z\in C$ the distances $\|x_k-z\|$ are nonincreasing.
Both $d(x_k,C)$ and $\|x_{k+1}-x_k\|$ are nonincreasing, $d(x_k,C)\to0$, and
for every integer $k\ge0$,

$$
\|x_{k+1}-x_k\|^2\le\frac{\theta}{(k+1)(1-\theta)}\,d(x_0,C)^2.
$$

## Depends on

- [Firmly nonexpansive and averaged operators](../convex-analysis-and-variations/optimization-algorithms/performance-estimation-and-verifiable-modeling/function-and-operator-interpolation/firmly-nonexpansive-and-averaged-operators.md)
- [Nonexpansive self-map](browder-g-hde-kirk-fixed-point-theorem/is-nonexpansive-self-map.md)
- [The distance to a set is 1-Lipschitz](../../Topology/metric-spaces/distance-to-a-set.md)

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../Topology/metric-spaces/heine-borel.md)
- [Bolzano–Weierstrass in a proper pseudometric space](../sequences-and-series/limits-of-real-sequences/bolzano-weierstrass.md)

## Sources

- E. K. Ryu and W. Yin, [*Large-Scale Convex Optimization: Algorithms and Analyses via Monotone Operators*](https://large-scale-book.mathopt.com/LSCOMO.pdf), Cambridge University Press, 2022, authors’ PDF compiled 20 April 2023, p. 6 (distance), §2.3, pp. 32–33 (nonexpansive and averaged operators), §2.4.2, Theorem 1, pp. 35–37 (convergence, monotonicity and bound).
