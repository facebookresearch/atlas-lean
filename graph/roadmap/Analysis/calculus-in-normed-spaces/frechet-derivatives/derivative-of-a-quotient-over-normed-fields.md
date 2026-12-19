# Derivative of a quotient over normed fields

Let $K$ and $L$ be nontrivially normed fields, with $L$ a normed algebra over $K$. Let $c,d:K\to L$ have derivatives $c',d'\in L$ at $x\in K$, respectively. If $d(x)\ne 0$, then the function $t\mapsto c(t)/d(t)$ has derivative

$$
\frac{c'd(x)-c(x)d'}{d(x)^2}
$$

at $x$. The quotient is taken to be zero at any zero of $d$.

## Sources

- Mathlib, [`HasDerivAt.div`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Inv.lean#L174-L176), revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
