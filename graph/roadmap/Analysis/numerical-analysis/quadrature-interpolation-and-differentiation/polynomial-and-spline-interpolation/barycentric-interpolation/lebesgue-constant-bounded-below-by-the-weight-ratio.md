# The Lebesgue constant is bounded below by the ratio of the barycentric weights

Let $n \ge 1$ be an integer, let $a < b$ be real numbers and let $x_0,\dots,x_n$ be distinct nodes in $[a,b]$. Write $w_j$ for their [barycentric weights](barycentric-weights.md) and $\ell_j$ for their Lagrange basis polynomials. The Lebesgue constant

$$
\Lambda_n = \max_{x \in [a,b]} \sum_{j=0}^n |\ell_j(x)|
$$

is the operator norm of Lagrange interpolation on $C([a,b],\mathbb R)$ with the supremum norm. It satisfies

$$
\Lambda_n \ge \frac{1}{2n^2}\,\frac{\max_{0 \le j \le n}|w_j|}{\min_{0 \le j \le n}|w_j|}.
$$

## Depends on

- [Barycentric weights](barycentric-weights.md)
- [Lebesgue function](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/lebesgue-function.md)
- [Lagrange interpolant](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-interpolant.md)
- [Evaluated Lagrange basis polynomial](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-basis.md)

## Proof depends on

- [Markov's inequality for polynomial derivatives](../../../../approximation-theory/polynomial-approximation-and-interpolation/markov-inequality-for-polynomial-derivatives.md)
- [Derivative of a Lagrange basis polynomial at another node](off-diagonal-lagrange-basis-derivative.md)

## Sources

- J.-P. Berrut and L. N. Trefethen, [*Barycentric Lagrange Interpolation*](https://people.maths.ox.ac.uk/trefethen/barycentric.pdf), *SIAM Review* 46(3) (2004), 501–517, §§2–3, (2.1) and (3.2) for the basis and weights; §9.1, pp. 511–512, (9.1), the maximum formula and (9.2) for the Lebesgue constant and its lower bound; §9.3, (9.4) for the off-diagonal derivatives.
