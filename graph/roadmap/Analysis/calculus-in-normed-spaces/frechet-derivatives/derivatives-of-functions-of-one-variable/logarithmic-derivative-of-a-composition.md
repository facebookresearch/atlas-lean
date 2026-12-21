# Chain rule for the logarithmic derivative of a composition

Let $K$ and $L$ be nontrivially normed fields, with $L$ a normed algebra over $K$. Let $g:K\to L$, $f:L\to L$ and $x\in K$. Assume that $g$ is differentiable over $K$ at $x$ and that $f$ is differentiable over $L$ at $g(x)$.

For a function $h$ differentiable at $t$, write $\mathcal L h(t)=h'(t)/h(t)$ for its logarithmic derivative. Division by zero is defined to give zero. Then

$$
\mathcal L(f\circ g)(x)=\mathcal L f(g(x))\,g'(x).
$$

Here the derivative of the composition is taken over $K$. The multiplier is the ordinary derivative of $g$. Neither $g(x)$ nor $f(g(x))$ is required to be nonzero. If $f(g(x))=0$, both logarithmic derivatives in the identity are zero by convention.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib.Analysis.Calculus.LogDeriv`: [logDeriv_comp](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/LogDeriv.lean#L141-L144 "logDeriv_comp"), with the [field assumptions and definition of the logarithmic derivative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/LogDeriv.lean#L26-L34).
