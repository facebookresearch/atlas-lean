# The logarithmic derivative of a natural power

Let $D$ be a derivation on a field $F$, with $\ell_D(x)=D(x)/x$ and $\ell_D(0)=0$. For every $a\in F$ and every natural number $n$, including zero,

$$\ell_D(a^n)=(n\cdot1_F)\,\ell_D(a).$$

There is no nonzero-base or characteristic-zero hypothesis. The multiplier is the image of $n$ in the field.

## Sources

- R. C. Churchill, [*Liouville’s Theorem on Integration in Terms of Elementary Functions*](https://ksda.ccny.cuny.edu/PostedPapers/liouv06.pdf), corrected and extended September 2006 version, §4, (4.1), p. 18, for the formula on a nonzero input. The pinned natural-power identity also includes $a=0$ under total division.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Differential.logDeriv_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Differential/Basic.lean#L49 "Differential.logDeriv_pow").
