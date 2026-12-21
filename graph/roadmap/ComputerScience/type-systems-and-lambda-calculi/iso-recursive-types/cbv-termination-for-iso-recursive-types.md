# Call-by-value termination for iso-recursive types

A term $e$ of the lambda calculus with iso-recursive types terminates, written $e\Downarrow$, if there are a nonnegative integer $n$ and terms $e_0,\ldots,e_n$ such that $e_0=e$, $e_n$ is a value, and $e_i\longrightarrow e_{i+1}$ for every integer $0\le i<n$, where $\longrightarrow$ is the one-step call-by-value reduction with fold and unfold. In particular, zero steps suffice when $e$ is already a value.

## Depends on

- [Terms of the lambda calculus with iso-recursive types](tm.md)
- [Values of the lambda calculus with iso-recursive types](value.md)
- [Call-by-value reduction with fold and unfold](step.md)

## Proof depends on

None.

## Sources

- D. Dreyer, A. Ahmed, and L. Birkedal, "Logical Step-Indexed Logical Relations", Logical Methods in Computer Science 7(2:16), 2011, doi:10.2168/LMCS-7(2:16)2011, Section 4.2, notation for evaluation to a value, p. 12; Section 4.6, proof of Theorem 4.23, p. 19.
