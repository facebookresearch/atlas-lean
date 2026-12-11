# Testing smooth and real-analytic hypersurface data in graph coordinates

Let $M\subset\mathbb R^n$ be a smooth real hypersurface and $f:M\to\mathbb C$. The following are equivalent:

- At each point of $M$, the data $f$ agree locally on $M$ with a smooth function defined on an ambient open neighborhood.
- Whenever a piece of $M$ is written in graph coordinates as $y=\varphi(x)$, with $x\in\mathbb R^{n-1}$ and $y\in\mathbb R$, the function $x\mapsto f(x,\varphi(x))$ is smooth on the parameter domain.

For a real-analytic hypersurface the same equivalence holds with real-analytic extensions, graph coordinates and parameter functions throughout. The extension in this criterion is in real variables, not a holomorphic extension.

## Depends on

- [Local defining function](../../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/is-local-defining-function.md): a local defining function describes the hypersurface itself as a regular zero set; the graph coordinates in the criterion are taken in the indicated smooth or real-analytic class.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): smoothness of the ambient function is tested on open subsets of Euclidean space, not by taking derivatives within an arbitrary closed set.
- [Real-analytic functions on open subsets of $\mathbb{R}^n$](../../../potential-theory/regularity-of-harmonic-functions/real-analytic-function.md): in the real-analytic case the real and imaginary parts are locally given by convergent power series in real coordinates.

## Proof depends on

- [Composition of continuously differentiable maps on sets](../../../calculus-in-normed-spaces/smooth-maps/composition-on-sets.md): for the forward implication, compose the local ambient extension with the graph map $x\mapsto(x,\varphi(x))$. For the reverse implication, compose the parameter function with the first projection $(x,y)\mapsto x$ on a product neighborhood of the point. This function agrees with $f$ on the graph. The graph map and projection preserve the chosen regularity class.

## Related topics

- [Recognising a sheet in a subset of space](../../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/smooth-embedded-surface-patches/recognising-a-sheet.md): the graph test there concerns a surface in three-space itself; the present criterion tests functions on an already given hypersurface.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=110), v4.5 (December 9, 2026), §3.2, Definition 3.2.1 and Proposition 3.2.2, printed p. 110. The equivalence is stated; its proof is posed as [Exercise 3.2.1, p. 111](https://www.jirka.org/scv/scv.pdf#page=111). The two compositions above independently verify the equivalence. For real-analytic composition see also §3.1, Proposition 3.1.10, pp. 109–110.
- Pinned Mathlib: forming the graph map uses [smooth pairing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ContDiff/Basic.lean#L561-L565) or [real-analytic pairing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Constructions.lean#L348-L351).
