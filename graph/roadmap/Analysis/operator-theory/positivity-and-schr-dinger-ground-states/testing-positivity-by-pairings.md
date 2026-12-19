# Testing positivity by pairings

A bounded operator $T$ on $L^2(\mathbb R^n)$ is positivity preserving if and only if $\langle g,Tf\rangle$ is real and nonnegative for every pair of nonzero nonnegative functions $f,g$. It is positivity improving if and only if the same pairings are real and strictly positive for every such pair.

## Depends on

- [Preserving and improving positivity in $L^2$](preserving-and-improving-positivity-in-l2.md)
- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=284), 2nd ed., AMS Graduate Studies in Mathematics 157, §10.5, pairing characterization immediately following the positivity definitions on p. 272.
- For the scalar integral test, pinned Mathlib [integral_pos_iff_support_of_nonneg_ae](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L793-L797) concerns an integrable nonnegative real function; it is not an operator criterion.
