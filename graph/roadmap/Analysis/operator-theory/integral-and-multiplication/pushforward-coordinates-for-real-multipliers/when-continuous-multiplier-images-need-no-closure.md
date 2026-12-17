# When continuous multiplier images need no closure

Let $A$ be coordinate multiplication on its maximal domain $\{h\in L^2(\mu):x h(x)\in L^2(\mu)\}$ in $L^2(\mathbb R,\mu;\mathbb C)$ for a finite positive Borel measure $\mu$, and let $M_f$ be maximal multiplication by a real Borel function $f$. Then

$$\sigma(M_f)\subseteq\overline{f(\sigma(A))}.$$

For continuous $f$ this is equality. If $f$ is continuous and either $\sigma(A)$ is bounded or $|f(x)|\to\infty$ as $|x|\to\infty$, the image is closed and $\sigma(M_f)=f(\sigma(A))$.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Support of the image measure as multiplier spectrum](support-of-the-image-measure-as-multiplier-spectrum.md): apply the support identity also to the coordinate multiplier. The complement of $\sigma(A)$ is open and null, so every point separated from $f(\sigma(A))$ has a neighborhood with null preimage. Conversely, for continuous $f$, each neighborhood of $f(x)$ pulls back to a neighborhood of $x$ and has positive measure if $x\in\sigma(A)$. On the line the support has full measure: every point outside it lies in a zero-mass interval with rational endpoints, of which there are only countably many.
- [The image of a compact subset under a map continuous on it](../../../../Topology/compactness/compact-subsets/image-of-compact-subset.md): a bounded closed spectrum in the real line is compact, with compact (hence closed) continuous image. Under growth at infinity, a convergent sequence $f(x_n)$ with $x_n\in\sigma(A)$ has bounded preimages $x_n$; pass to a convergent subsequence and use closedness of the spectrum and continuity of $f$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=125), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.2, Lemma 3.11, (3.72)–(3.73), p. 113, and continuous-image and subsequence arguments on p. 114; coordinate support identity (3.65), p. 113.
- The complement of the closed support of a finite Borel measure on the real line is null; see [the support lemma in pinned Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Support.lean#L198-L203).
