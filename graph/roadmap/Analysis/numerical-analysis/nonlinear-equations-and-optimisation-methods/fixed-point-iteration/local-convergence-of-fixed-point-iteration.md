# Local convergence of fixed-point iteration

Let $I \subseteq \mathbb{R}$ be an open interval, let $g : I \to \mathbb{R}$ be twice continuously differentiable on $I$, and let $p \in I$ be a fixed point, $g(p) = p$, with $|g'(p)| < 1$. Then there are $\delta > 0$ and $L < 1$ with $[p - \delta, p + \delta] \subseteq I$ such that for every starting value $x_1 \in [p - \delta, p + \delta]$ the fixed-point iterates $x_{k+1} = g(x_k)$, $k = 1, 2, \dots$, satisfy:

1. every $x_k$ lies in $[p - \delta, p + \delta]$, and $|x_k - p| \le L^{k-1} |x_1 - p|$ for every $k \ge 1$, so $x_k \to p$;
2. if $x_k \ne p$ for every $k$, then

    $$\lim_{k \to \infty} \frac{|x_{k+1} - p|}{|x_k - p|} = |g'(p)| .$$

So when $g'(p) \ne 0$ the iteration converges linearly with rate $\sigma = |g'(p)|$, and when $g'(p) = 0$ the error ratios tend to $0$. The constant $L$ can be taken to be any number with $|g'(p)| < L < 1$, with $\delta$ depending on $L$.

Proof sketch: by continuity of $g'$ at $p$ choose $\delta$ with $|g'(x)| \le L$ on $[p - \delta, p + \delta]$. The mean value theorem gives $|g(x) - p| = |g(x) - g(p)| \le L |x - p|$ there, so the interval is mapped into itself and the error contracts by $L$ at each step. On that interval part 1 is the Banach fixed-point theorem for a map contracting on a complete set ([`ContractingWith.exists_fixedPoint'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Contracting.lean#L154 "ContractingWith.exists_fixedPoint'") in Mathlib). For the ratio, Taylor's theorem with the Lagrange remainder gives $x_{k+1} - p = g(x_k) - g(p) = g'(p)(x_k - p) + \tfrac12 g''(\eta_k)(x_k - p)^2$ with $\eta_k$ between $x_k$ and $p$, which is the error expansion (4.2.3) of the first source; dividing by $x_k - p$ and using $x_k \to p$ and the boundedness of $g''$ on $[p - \delta, p + \delta]$ gives the limit.

## Proof depends on

- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Taylor's theorem with the Lagrange remainder](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)

## Related topics

- [Newton's method](../newton-s-method/README.md): Newton's method is the fixed-point iteration of $g(x) = x - f(x)/f'(x)$, for which $g'(r) = 0$ at a simple root $r$.
- [Bisection method](../bisection-method/README.md)

## Sources

- T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical Computation*, online edition, Section 4.2, Fixed-point iteration: Definition 4.2.2, the error expansion (4.2.2)–(4.2.3) for a map with two continuous derivatives and Observation 4.2.1, Definition 4.2.3 (linear convergence and the rate $\sigma = |g'(p)|$), Theorem 4.2.1 (contraction mapping) and Corollary 4.2.1. <https://fncbook.com/fixed-point>
- D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of Mathematics, University of Maryland, version of 4 January 2021, Section 2.2, Theorem 2.6 (contraction mapping) and Remarks 1 and 2 after it (the derivative criterion and its local version). <https://www.math.umd.edu/~dlevy/resources/notes.pdf>
