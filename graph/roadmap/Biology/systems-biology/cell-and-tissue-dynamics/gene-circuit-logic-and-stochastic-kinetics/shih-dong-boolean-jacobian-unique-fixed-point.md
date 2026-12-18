# Shih-Dong theorem: a Boolean network whose local interaction graphs are all acyclic has a unique fixed point

A Boolean network whose local interaction graphs are all acyclic has exactly one fixed point, a combinatorial analogue of the Jacobian conjecture that strengthens Robert's theorem on globally acyclic networks.

Let $f:\{0,1\}^n\to\{0,1\}^n$ and, for $x\in\{0,1\}^n$, let the discrete Jacobian $f'(x)$ be the Boolean matrix with $f'(x)_{ij}=1$ exactly when $f_i(x)\ne f_i(\bar x^j)$, where $\bar x^j$ flips coordinate $j$. Let $G(x)$ be the directed graph on $\{1,\dots,n\}$ with an edge $j\to i$ when $f'(x)_{ij}=1$.

**Theorem (Shih and Dong, 2005).** Under the hypotheses above, if $G(x)$ has no directed cycle for every $x\in\{0,1\}^n$, then $f$ has exactly one fixed point:

$$
\forall x\in\{0,1\}^n:\ G(x)\ \text{acyclic}\ \implies\ \exists!\,x^{*}:\ f(x^{*})=x^{*}.
$$

Equivalently, every discrete Jacobian is nilpotent; Robert's theorem is the special case in which the union of all $G(x)$, the global interaction graph, is acyclic.

## Depends on

- [Interaction graph of a Boolean network](../../../../Biology/systems-biology/stochastic-mass-action-metabolic-control-and-flu/influences.md)

## Proof depends on

- [Interaction graph of a Boolean network](../../../../Biology/systems-biology/stochastic-mass-action-metabolic-control-and-flu/influences.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Discrete Jacobian matrices and local interaction graphs.
2. Robert's theorem as the global-acyclicity special case.
3. Inductive proof by restriction to subcubes and analysis of sign changes.
4. Existence and uniqueness of the fixed point.

## Sources

- [M.-H. Shih and J.-L. Dong, *A combinatorial analogue of the Jacobian problem in automata networks*, Advances in Applied Mathematics 34(1) (2005), 30-46.](https://doi.org/10.1016/j.aam.2004.06.002)
