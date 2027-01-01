# A Taylor shift preserves polynomial degree

Let $R$ be a semiring, $b\in R$ and $p\in R[t]$. The Taylor shift
$\tau_b p$ replaces each term $a_i t^i$ by $a_i(t+b)^i$, keeping the
coefficient on the left. Then

$$
\deg(\tau_b p)=\deg p.
$$

The degree of zero is $-\infty$. Multiplication in $R$ need not be commutative.

## Sources

- Mathlib, [`Polynomial.degree_taylor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Taylor.lean#L107-L111).
