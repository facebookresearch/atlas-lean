# Derivative of a function into a product of normed spaces

Let $\mathbb K$ be a nontrivially normed field, let $(E_i)_{i \in \iota}$ be a family of normed spaces over $\mathbb K$ indexed by any set $\iota$, and give the product $\prod_{i \in \iota} E_i$ the product topology. Let $\varphi : \mathbb K \to \prod_i E_i$, $\varphi' \in \prod_i E_i$ and $x \in \mathbb K$. Then $\varphi$ has derivative $\varphi'$ at $x$ if and only if, for every $i \in \iota$, the coordinate function $t \mapsto \varphi(t)_i$ has derivative $\varphi'_i$ at $x$.

Here a function $f : \mathbb K \to V$ into a topological vector space has derivative $v$ at $x$ when $f(y) = f(x) + (y - x)\, v + o(y - x)$ as $y \to x$, the remainder being small for the topology of $V$; for a normed space $V$ this is the usual derivative. When $\iota$ is finite, the product topology is the topology of the norm $\max_i \|v_i\|$.

## Sources

- Mathlib, [`hasDerivAt_pi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Prod.lean#L79 "hasDerivAt_pi").
