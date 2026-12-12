# Hall-Wake functional differential equation for steady size distributions of dividing cells

For cells growing at constant speed and dividing into equal halves, the steady size distribution solves a pantograph-type functional differential equation that has a unique positive solution up to scaling.

Let cells grow in size at constant speed $1$ and divide into two equal halves at size-dependent rate $b(x)$, where $b$ is continuous, nonnegative, $b(x) = 0$ for $x \le \alpha$ with $\alpha > 0$, and $\int_\alpha^\infty b(x)\,dx = \infty$ (every cell eventually divides). Steady (balanced) size distributions with population growth rate $\lambda$ satisfy the functional differential equation below.

**Theorem (Hall and Wake, 1989).** For the equation $n'(x) = -(\lambda + b(x))n(x) + 4b(2x)n(2x)$ on $x > 0$ there are a unique $\lambda > 0$ and, up to a positive multiple, a unique nonnegative integrable solution $n \not\equiv 0$, which vanishes for $x < \alpha/2$ and is given by an explicit series:

$$
n'(x) = -\bigl(\lambda + b(x)\bigr)n(x) + 4b(2x)\,n(2x), \qquad \int_0^\infty n(x)\,dx < \infty.
$$

The growth rate $\lambda$ is determined by the condition that the solution be integrable, an Euler–Lotka-type equation for the division-time distribution.

## Depends on

None.

## Proof depends on

- [Krein–Rutman theorem](../../../Analysis/operator-theory/spectral-theory/krein-rutman.md)
- [Sharpe–Lotka–Feller renewal theorem](../../../Biology/population-dynamics/matrix-population-models/tendsto-exp-neg-mul-births.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Size-structured cell growth with constant individual growth speed and binary fission.
2. The steady-state pantograph-type functional differential equation and its series solution.
3. Existence and uniqueness of lambda and of the positive integrable solution.

## Sources

- [A. J. Hall and G. C. Wake, *A functional differential equation arising in modelling of cell growth*, J. Austral. Math. Soc. Ser. B 30 (1989), 424-435](https://doi.org/10.1017/S0334270000006366)
