# Injective Borel coordinates for a real multiplier

Let $\mu$ be a finite positive Borel measure on $\mathbb R$, let $f:\mathbb R\to\mathbb R$ be injective and Borel, and set $\nu(B)=\mu(f^{-1}(B))$ for Borel $B$. The change of coordinates

$$U:L^2(\mu;\mathbb C)\longrightarrow L^2(\nu;\mathbb C),\qquad (Uh)(y)=h(f^{-1}(y))\quad(y\in f(\mathbb R))$$

is unitary, with arbitrary values off the image modulo $\nu$-null sets. It intertwines multiplication by $f(x)$ on the source and multiplication by $y$ on the target, both on their maximal domains: $fh\in L^2(\mu)$ exactly when $y(Uh)(y)\in L^2(\nu)$. Its inverse sends $g$ to $g\circ f$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../spectral-theory/separable-unbounded-spectral-multiplication.md): multiplication domains are tested with the coordinate weight: the pullback is an isometry for the ordinary norm by (3.68), and the same formula with the extra squared coordinate gives the graph-domain equivalence. Injectivity gives an inverse on the Borel image.

## Expansion

Attach the real Borel measurable embedding theorem that supplies the measurable inverse on the image in Lemma 3.10, and the pushforward integration rule (3.68) used for the ordinary and coordinate-weighted norms, p. 113.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=125), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.2, coordinate model (3.64), change of measure (3.67)–(3.70), and Lemma 3.10, (3.71), p. 113.
- For the measurable inverse on the image, see [Lusin–Souslin in pinned Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L881-L889); for the norm and weighted-domain equalities, apply [integration against a pushforward measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Lebesgue/Map.lean#L30-L34) to the squared modulus and the coordinate-weighted squared modulus.
