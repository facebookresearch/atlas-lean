# Chain rule for polynomial evaluation in a differential algebra

Let $A$ and $B$ be commutative rings with identity and derivations $D:A\to A$ and $E:B\to B$. Suppose $B$ is an $A$-algebra whose structure map $i:A\to B$ satisfies $E(i(a))=i(D(a))$ for every $a\in A$.

For $f\in A[X]$, write $f^D$ for the polynomial obtained by [differentiating its coefficients](coefficient-derivation.md) and $f'$ for its formal derivative in $X$. For every $x\in B$, evaluating coefficients via $i$ gives

$$
E(f(x))=f^D(x)+f'(x)E(x).
$$

## Sources

- Pinned Mathlib: [Differential.deriv_aeval_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Derivation/MapCoeffs.lean#L127 "Differential.deriv_aeval_eq") and the [compatibility condition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Derivation/DifferentialRing.lean#L49 "DifferentialAlgebra").
