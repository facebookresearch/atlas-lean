# Stone–Weierstrass theorem for lattices of continuous functions

Let $X$ be a compact topological space and $C(X)$ the space of continuous functions $X \to \mathbb R$ with the sup norm. Let $L \subseteq C(X)$ be a nonempty set that is closed under pointwise minimum and maximum ($f, g \in L \Rightarrow \min(f,g), \max(f,g) \in L$). Suppose $L$ *separates points strongly*: for every function $v : X \to \mathbb R$ and all $x, y \in X$ there is $f \in L$ with $f(x) = v(x)$ and $f(y) = v(y)$. Then $L$ is dense in $C(X)$.

## Depends on

None beyond the definitions on this page.

## Proof depends on

None beyond the statement prerequisites. For each $f \in C(X)$, $x \in X$ and $\varepsilon > 0$, a finite maximum of interpolating functions lies below $f + \varepsilon$ and above $f - \varepsilon$ near $x$. A finite minimum over $x$, by compactness, approximates $f$ uniformly.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `ContinuousMap.sublattice_closure_eq_top`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/StoneWeierstrass.lean#L163-L166.
