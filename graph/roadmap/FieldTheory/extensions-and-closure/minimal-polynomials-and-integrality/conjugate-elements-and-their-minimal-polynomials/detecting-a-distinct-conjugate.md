# When a separable element has a different conjugate in the same field

Let $L/K$ be a field extension and $x\in L$. Assume that $x$ is separable over $K$ and that its minimal polynomial $m_x\in K[X]$ splits into linear factors after its coefficients are mapped to $L$. Then $x$ lies outside the image of $K\to L$ if and only if there exists $y\in L$ different from $x$ whose minimal polynomial over $K$ is also $m_x$. Both hypotheses concern this element or its polynomial; the entire extension need not be normal or separable.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [notMem_iff_exists_ne_and_isConjRoot](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/IsConjRoot.lean#L375 "notMem_iff_exists_ne_and_isConjRoot").
