# The support of a finite measure from the imaginary boundary liminf

Let $\mu$ be a finite positive Borel measure on $\mathbb R$ and let $F(z)=\int_{\mathbb R}(t-z)^{-1}\,d\mu(t)$ for $\operatorname{Im}z>0$. Define

$$M=\left\{x\in\mathbb R:\liminf_{y\downarrow0}\operatorname{Im}F(x+iy)>0\right\}.$$

Then $\sigma(\mu)=\overline M$, with ordinary closure in $\mathbb R$. Here $\sigma(\mu)$ is the closed support of $\mu$: it consists of the real $x$ for which every centered open interval has positive $\mu$-mass. It is also the spectrum of the maximal operator $Af(t)=t f(t)$ on $L^2(\mathbb R,\mu)$, with domain $\{f\in L^2:t f(t)\in L^2\}$. The lower limit may be $+\infty$.

## Depends on

- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md): finite means finite total mass.
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md): the underlying measurable sets are the Borel sets of the real line.
- [Stieltjes transform of a probability measure](../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md): the same integral and sign convention apply here without probability normalization.
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md): take the usual closure, including all limit points of the displayed set.
- [Essential range](../multiplication-operators-on-l/essential-range.md): for the coordinate function the essential-range test is that every interval about the point has positive measure.

## Proof depends on

- [A point lies in the closure of a subset of a topological space iff every open set containing the point meets the subset](../../../../Topology/topological-spaces/closure-neighbourhood-characterization.md): off the closed support, the transform extends holomorphically and is real on the real axis, so its imaginary boundary value is zero. Conversely $M$ carries $\mu$ by the boundary-value theorem. Every interval of positive $\mu$-mass thus meets $M$, which is precisely the closure condition.

## Expansion

Attach the boundary-value result giving full measure to the positive-liminf set in (3.80): the imaginary part has a positive finite or infinite vertical limit at almost every point for the measure (Theorem 3.27 and the support discussion on p. 116).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=128), second edition, AMS Graduate Studies in Mathematics 157, §3.2, Lemma 3.13 and (3.80), p. 116; the measure spectrum and transform are (3.61)–(3.62), p. 112. The coordinate-multiplier domain and its spectral identification are (3.64)–(3.65), p. 113; see also the maximal-multiplier spectrum formula (2.77), p. 84. The lower limit printed in (3.80) is used here. See also Theorem 3.9, p. 112, Lemma 3.25, p. 125, and Theorem 3.27, p. 126. Pinned Mathlib gives [neighborhoods of a point in the measure support](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Support.lean#L70-L76) and [analyticity of the resolvent transform off the support](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/ResolventTransform.lean#L178-L184).
