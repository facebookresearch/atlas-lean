# The roundoff error of a floating-point sum is small and representable

Let $p \ge 1$, and let $a$ and $b$ be [binary floating-point numbers](../is-float.md) with $p$-bit significands and unbounded exponent, and let $\mathrm{fl}(a + b)$ be a binary floating-point number with $p$-bit significand closest to $a + b$ (rounding to nearest, with any rule for ties; ties to even is one instance), and write $\mathrm{fl}(a + b) = a + b + \mathrm{err}$. Then

$$|\mathrm{err}| \le \min(|a|, |b|),$$

and $\mathrm{err}$ is itself a floating-point number with a $p$-bit significand. The same holds for subtraction.

## Related topics

- [Round to nearest, ties to even](../fl.md)

## Sources

- J. R. Shewchuk, "Adaptive precision floating-point arithmetic and fast robust geometric predicates", *Discrete & Computational Geometry* 18(3):305–363, 1997; technical report version CMU-CS-96-140R, Section 2.2, Lemma 1 and Corollary 2 with their proofs. <https://people.eecs.berkeley.edu/~jrs/papers/robustr.pdf>
