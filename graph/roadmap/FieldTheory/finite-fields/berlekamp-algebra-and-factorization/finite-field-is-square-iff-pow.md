# Euler's criterion for nonzero squares in a finite field of odd characteristic

Let $F$ be a finite field with $\operatorname{char}(F) \ne 2$ and cardinality $q = |F|$ (so $q$ is odd). A nonzero element $a \in F$ is a square in $F$ if and only if $a^{(q - 1)/2} = 1$, where the exponent $(q - 1)/2$ equals the integer quotient $\lfloor q / 2 \rfloor$.

## Sources

- Mathlib: [`FiniteField.isSquare_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Basic.lean#L843 "FiniteField.isSquare_iff").
