# Right translation of the vector Fourier integral

Let $K$ be a commutative ring with identity (possibly the zero ring), $V,W$ be $K$-modules and $L:V\times W\to K$ be bilinear. Equip $V$ with a $\sigma$-algebra for which translation by each fixed vector is measurable. Let $\mu$ be a measure invariant under right translations on $V$. Let $\chi$ be a homomorphism from the additive group of $K$ to the multiplicative group of complex numbers of modulus one.

For a complex normed vector space $E$ and any function $f:V\to E$, write

$$
\mathcal F f(w)=\int_V \chi(-L(v,w))f(v)\,d\mu(v)\qquad(w\in W).
$$

The integral is the Bochner integral, taken to be zero if the integrand is not integrable or if $E$ is not complete. No continuity of $\chi$ or $L$ is assumed. For every $a\in V$ and $w\in W$,

$$
\mathcal F\big(v\mapsto f(v+a)\big)(w)=\chi(L(a,w))\,\mathcal F f(w).
$$

## Sources

- Mathlib, [`VectorFourier.fourierIntegral_comp_add_right`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/FourierTransform.lean#L105-L117) (statement and proof), [ambient hypotheses and integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/FourierTransform.lean#L72-L83), [measurability of each translation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Group/Arithmetic.lean#L60-L64) and [integral convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L157-L160).
