# The algebraic logarithmic derivative

Let $F$ be a field with a derivation $D:F\to F$, an additive map with $D(xy)=xD(y)+yD(x)$. Its **logarithmic derivative** is the function

The differential structure here is a [chosen derivation on the field](differential-on-a-commutative-ring.md).

$$
\ell_D:F\longrightarrow F,\qquad a\longmapsto D(a)/a.
$$

The convention here is total field division: $0^{-1}=0$, so the value at zero is zero. No logarithm function on $F$ is part of the definition.

## Sources

- R. C. Churchill, [*Liouville’s Theorem on Integration in Terms of Elementary Functions*](https://ksda.ccny.cuny.edu/PostedPapers/liouv06.pdf), corrected and extended September 2006 version, §4, opening paragraph and (4.1), p. 18, for the quotient expression on nonzero elements. The value at zero is the convention of the pinned definition.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Differential.logDeriv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Differential/Basic.lean#L29 "Differential.logDeriv").
