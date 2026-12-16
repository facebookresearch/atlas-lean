# The symmetric Rouché inequality preserves zeros minus poles

Let $U\subseteq\mathbb C$ be open. A chain in $U$ is a finite integer combination of continuous paths $[a,b]\to U$ on compact intervals, each $C^1$ on finitely many closed pieces with nonzero velocity on each piece (one-sided at its endpoints). Let $\Gamma$ be a cycle: its chain is equivalent to a finite integer combination of closed such paths in $U$, where equivalence means that the integrals agree for every continuous complex-valued function on $U$. Off its trace, write $n(\Gamma;z)=(2\pi i)^{-1}\int_\Gamma (\zeta-z)^{-1}\,d\zeta$. Suppose this winding number vanishes outside $U$ and belongs to $\{0,1\}$ everywhere off the trace. Set $V=\{z\in U\setminus\operatorname{trace}(\Gamma):n(\Gamma;z)=1\}$.

Let $f,g$ be meromorphic on $U$, both finite and nonzero on the trace. Suppose

$$|f(z)-g(z)|<|f(z)|+|g(z)|\qquad(z\in\operatorname{trace}(\Gamma)).$$

If $N_f,P_f$ are the numbers of zeros and poles of $f$ in $V$, counted with their orders, and similarly for $g$, then $N_f-P_f=N_g-P_g$. The individual numbers of zeros or poles need not agree.

## Depends on


- [Meromorphic function on a region](../../isolated-singularities/meromorphic-function-on-a-region.md): take meromorphicity on each connected component of the open set.
- [Complex integral along a piecewise smooth path](../../../contour-integrals-and-antiderivatives/integral-on-a-piecewise-smooth-plane-path.md)
- [Path in a topological space](../../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md)
- [Fréchet derivative at a point](../../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Multiplicity of a root of $f = w$](../../../../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md)
- [Multiplicity of a pole](../../../../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/pole-mult.md): the positive order counted at each pole in the index-one region.
- [Normed vector space](../../../../../banach-spaces/normed-spaces/normed-space.md)
- [Winding number and null homology for a planar cycle](../../argument-principle/weights-and-signed-winding/null-homologous-plane-cycle.md)

## Proof depends on


- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): put $h=f/g$ near the trace. The strict inequality gives $|h-1|<|h|+1$, which excludes the nonpositive real axis. Thus the principal logarithm is defined on the image of a neighborhood of the trace, even though $h$ can have zeros and poles inside the cycle.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): on that neighborhood $(\operatorname{Log}\circ h)^{\prime}=h^{\prime}/h=f^{\prime}/f-g^{\prime}/g$.
- [Fundamental theorem of contour integration](../../../contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): the integral of the derivative of the local primitive is an endpoint difference on each smooth piece. Cauchy’s theorem for derivatives gives zero on the cycle (Corollary 3.2.6, p. 61); applying the argument principle to both logarithmic derivatives gives the signed comparison.
- [The argument principle for a cycle with indices zero or one](argument-principle-on-index-one-region.md)

## Related topics

- [Rouché's theorem](../rouche-zero-count-eq.md): the disc version uses a meromorphic function and a holomorphic additive perturbation under a one-sided inequality; the present statement compares two meromorphic functions through their signed counts.
- [Argument principle on a piecewise-smooth Jordan contour](../../argument-principle/argument-principle-on-a-piecewise-smooth-jordan-contour.md): for a single positively oriented Jordan contour the integral of a logarithmic derivative is the zero count minus the pole count.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=139), version 1.10 (November 5, 2026), §5.4.2, Theorem 5.4.2 and proof, pp. 139–140 (the footnote on p. 139 attributes the symmetric version to Estermann); Definitions 3.1.1, 3.1.9 and 3.2.5, pp. 52–53, 58–59 and 61, for paths, chain equivalence and cycles; Corollary 3.2.6, p. 61, for the integral of a derivative; §§4.1–4.2, pp. 94, 96, for winding and null homology. For the quotient identity see [pinned Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/LogDeriv.lean#L87-L92 "logDeriv_div").
