# Testing smooth and real-analytic hypersurface data in graph coordinates

Let $M\subset\mathbb R^n$ be a smooth real hypersurface, that is, near each of its points $M$ is the zero set of a smooth real function with nonvanishing gradient, and let $f:M\to\mathbb C$. A complex-valued function is called smooth (resp. real-analytic) when its real and imaginary parts are. The following are equivalent:

- At each point of $M$, the data $f$ agree locally on $M$ with a smooth function defined on an ambient open neighborhood.
- Whenever $W\subseteq\mathbb R^n$ is open and, after relabelling the coordinates as $(x,y)\in\mathbb R^{n-1}\times\mathbb R$, $M\cap W=\{(x,\varphi(x)):x\in V\}$ for an open $V\subseteq\mathbb R^{n-1}$ and a smooth $\varphi:V\to\mathbb R$, the function $x\mapsto f(x,\varphi(x))$ is smooth on $V$.

Let $M$ be a real-analytic hypersurface instead, that is, near each of its points $M$ is, after relabelling the coordinates, the graph of a real-analytic function of $n-1$ variables. Then the same equivalence holds with real-analytic ambient functions in the first condition, and with real-analytic $\varphi$ and real-analytic $x\mapsto f(x,\varphi(x))$ in the second. The extension in this criterion is in real variables, not a holomorphic extension.

## Depends on

- [Local defining function](../../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/curvature-of-regular-level-sets/is-local-defining-function.md): a local defining function describes the hypersurface itself as a regular zero set.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): smoothness of the ambient function is tested on open subsets of Euclidean space, not by taking derivatives within an arbitrary closed set.
- [Real-analytic functions on open subsets of $\mathbb{R}^n$](../../../potential-theory/regularity-of-harmonic-functions/real-analytic-function.md): in the real-analytic case the real and imaginary parts are locally given by convergent power series in real coordinates.

## Proof depends on

- [Implicit function theorem on open product neighbourhoods](../../../real-functions/multivariable-calculus/inverse-and-implicit-functions/exists-unique-implicit-graph.md): a nonvanishing partial derivative of the defining function gives the smooth graph chart.
- [Composition of continuously differentiable maps on sets](../../../calculus-in-normed-spaces/smooth-maps/composition-on-sets.md), for the smooth case: for the forward implication, compose the local ambient extension with the graph map $x\mapsto(x,\varphi(x))$. For the reverse implication, compose the parameter function with the first projection $(x,y)\mapsto x$ on a product neighborhood of the point. This function agrees with $f$ on the graph. The real-analytic case runs the same two compositions but needs that compositions of real-analytic maps, in the power-series sense, are real-analytic (Lebl, Proposition 3.1.10, pp. 109–110).

## Related topics

- [Recognising a sheet in a subset of space](../../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/smooth-embedded-surface-patches/recognising-a-sheet.md): the graph test there concerns a surface in three-space itself; the present criterion tests functions on an already given hypersurface.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=110), v4.5 (December 9, 2026), §3.2, Definition 3.2.1 and Proposition 3.2.2, printed p. 110. The equivalence is stated; its proof is posed as [Exercise 3.2.1, p. 111](https://www.jirka.org/scv/scv.pdf#page=111). The two compositions above independently verify the equivalence. The smooth hypersurface convention is Definition 2.2.1 (p. 54), and the real-analytic graph condition is Definition 3.1.9 (p. 109). For real-analytic composition see also §3.1, Proposition 3.1.10, pp. 109–110.
- Pinned Mathlib: forming the graph map uses [smooth pairing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ContDiff/Basic.lean#L555-L557) or [real-analytic pairing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Constructions.lean#L348-L351).
