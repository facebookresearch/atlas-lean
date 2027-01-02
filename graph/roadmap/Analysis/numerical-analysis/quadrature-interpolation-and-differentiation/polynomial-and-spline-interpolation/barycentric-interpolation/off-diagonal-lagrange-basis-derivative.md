# Derivative of a Lagrange basis polynomial at another node

Let $n \ge 1$ be an integer and let $x_0,\ldots,x_n$ be pairwise distinct real nodes with barycentric weights $w_0,\ldots,w_n$. For $0 \le i \le n$, let $\ell_i$ be the Lagrange basis polynomial associated with $x_i$. For distinct indices $i,j \in \{0,\ldots,n\}$, its derivative at $x_j$ is

$$\ell_i'(x_j)=\frac{w_i}{w_j(x_j-x_i)}.$$

## Depends on

- [Barycentric weights](barycentric-weights.md)
- [Evaluated Lagrange basis polynomial](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-basis.md)

## Proof depends on

- [Second barycentric formula](second-barycentric-formula.md)

## Sources

- J.-P. Berrut and L. N. Trefethen, "Barycentric Lagrange Interpolation", SIAM Review 46(3):501–517 (2004), doi:10.1137/S0036144502417715, Section 9.3, first-derivative formula in equation (9.4), p. 513.
