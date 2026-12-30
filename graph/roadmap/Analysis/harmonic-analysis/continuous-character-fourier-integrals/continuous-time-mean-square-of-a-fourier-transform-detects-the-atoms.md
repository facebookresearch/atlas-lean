# Wiener’s continuous-time mean-square formula on the real line

Let $\mu$ be a finite complex Borel measure on $\mathbb R$. Use the Fourier transform

$$\widehat\mu(t)=\int_{\mathbb R}e^{-itx}\,d\mu(x),\qquad t\in\mathbb R.$$

Then

$$\lim_{T\to+\infty}\frac1T\int_0^T |\widehat\mu(t)|^2\,dt
=\sum_{x\in\mathbb R}|\mu(\{x\})|^2.$$

The sum has finite value.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=162), second edition, AMS Graduate Studies in Mathematics 157, §5.2, Theorem 5.5 (Wiener), (5.13)–(5.14) and proof, printed pp. 150–151.
- Pinned Mathlib: [decomposition into two signed measures](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Complex.lean#L86-L93), [countability of disjoint positive-mass sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Typeclasses/SFinite.lean#L300-L303), and [integrating a complex exponential on a real interval](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean#L242-L250).
