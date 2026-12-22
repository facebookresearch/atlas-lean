# A Cantor quantile multiplier with purely singular continuous spectrum

Let $C$ be the middle-thirds Cantor set in $[0,1]$ and $F$ the Cantor staircase, extended by zero to the left and by one to the right. For $0<s<1$ define $Q(s)=\inf\{x:F(x)\ge s\}$. Multiplication by $Q$ on complex $L^2((0,1),ds)$ is a bounded self-adjoint operator with purely singular continuous spectrum: the whole space is its singular continuous spectral subspace, so every vector's spectral measure is atomless and carried by a Lebesgue-null set.

## Depends on

- [Multiplication operator on $L^2$](../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md): the monotone real function $Q$ is measurable and takes values in $[0,1]$. The real multiplier makes its bounded multiplication operator self-adjoint.
- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md): the generalized inverse is used because the staircase is constant on gaps.
- [Absolutely continuous, singular continuous and pure point spectral subspaces](../spectrum-of-self-adjoint-operators/spectral-subspaces-of-the-three-measure-types.md)
- [The ternary Cantor set as an intersection](../../../../Topology/descriptive-set-theory/cantor-s-ternary-set/the-ternary-cantor-set-as-an-intersection.md)

## Proof depends on

- [The quantile function as a generalized inverse of the cdf](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-le-iff.md): write $\nu$ for the Cantor probability measure with distribution function $F$. For each $x$, the Lebesgue measure of $\{s:Q(s)\le x\}$ equals that of $\{s:s\le F(x)\}$ in $(0,1)$, namely $F(x)$. Thus $Q$ pushes Lebesgue measure forward to $\nu$, since probabilities agreeing on all left half-lines agree on Borel sets. The continuity of $F$ rules out atoms. The measure is carried by $C$, that is, $\nu(\mathbb R\setminus C)=0$: the staircase is constant on each removed gap, and the Cantor set has length zero since the stage-$n$ remaining intervals have total length $(2/3)^n$.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): for a Borel set $E$ the spectral projection multiplies by $1_{Q^{-1}(E)}$: these multiplication projections add strongly on disjoint unions, and their coordinate integral is the multiplier $Q$, so uniqueness of spectral resolution applies. Hence $\mu_v(E)=\int_{Q^{-1}(E)}|v(s)|^2ds$ for every vector $v$. This is absolutely continuous with respect to $\nu$, because a $\nu$-null set has null inverse image. Consequently every $\mu_v$ is atomless and is carried by the same Lebesgue-null set $C$. This is pure singular continuous spectral type.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=129), AMS Graduate Studies in Mathematics 157 (2014), §3.2, Problem 3.16, printed p. 117. Constructing a purely singular continuous multiplication operator on interval Lebesgue space is posed as an exercise in Problem 3.16. Its hint suggests reversing the Cantor function; the example following Lemma A.47, pp. 338–339, gives the staircase and its singular measure. Formula (3.69), p. 113, gives the spectral projections as inverse-image indicators.
