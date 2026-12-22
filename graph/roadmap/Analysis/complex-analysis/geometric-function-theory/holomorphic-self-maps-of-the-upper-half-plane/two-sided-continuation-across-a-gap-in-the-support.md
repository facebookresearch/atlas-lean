# Two-sided continuation of a Borel transform detects gaps in the support

Let $\mu$ be a finite positive Borel measure on $\mathbb R$ and define its Borel transform on both open half-planes by

$$F(z)=\int_{\mathbb R}\frac{1}{t-z}\,d\mu(t).$$

For a real point $x$, there exists a disk about $x$ and a holomorphic function there agreeing with $F$ at **all nonreal points** of the disk if and only if $x\notin\operatorname{supp}\mu$. Here the support consists of those points every open interval about which has positive mass. Thus the transform on the two half-planes extends across exactly the gaps in this closed set. The assertion does not concern analytic continuation of just one of its half-plane restrictions.

## Depends on

- [Stieltjes transform of a probability measure](../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md): use the same reciprocal and sign on the lower half-plane as on the upper one; normalize a nonzero finite positive measure to a probability measure if needed.
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md): the measure is on the real Borel sets and the real intervals in the support criterion are open.

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): a disk whose closure stays away from the support has uniformly bounded reciprocal kernels and derivatives there. Since the total mass is finite, the same integral defines a holomorphic function throughout that disk.
- [Stieltjes inversion formula](../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-perron-inversion-and-weak-convergence.md): if the two restrictions agree with one holomorphic function across $x$, the upper and lower values approach the same limit uniformly on a smaller closed interval. Inversion on a subinterval containing $x$ with non-atomic endpoints then gives zero mass.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=124), AMS Graduate Studies in Mathematics 157 (2014), §3.2, (3.61)–(3.63), Theorem 3.9 and the observation immediately after its proof, printed p. 112. The argument there invokes Stieltjes inversion, Theorem 3.23, (3.104), p. 123. The two-half-plane requirement specifies which function is being extended.
- Pinned mathlib4: [`MeasureTheory.analyticOn_resolventTransform`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/ResolventTransform.lean#L178-L184) gives analyticity off the support, not the converse across the real axis.
