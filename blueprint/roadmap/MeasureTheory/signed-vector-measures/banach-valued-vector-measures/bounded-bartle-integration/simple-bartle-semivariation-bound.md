# Semivariation bounds simple vector integration

If \(s\) is a real measurable finite-range function, \(A\in\Sigma\), \(M\ge0\), and \(|s(x)|\le M\) for \(x\in A\), then\n\n$$\lVert I_\mu(s;A)\rVert\le M\operatorname{sv}_\mu(A).$$

## Proof outline

Apply each dual functional of norm at most one to the finite sum. Its absolute value is bounded by M times the scalarized total variation on A. Take the dual supremum. The case M=0 is immediate.

## Depends on

- [Canonical finite-range integration against a vector measure](simple-bartle-integral.md)
- [Real semivariation of a vector measure](../measure-variation/real-semivariation.md)

## Proof depends on

- [The canonical bidual map preserves norms](../../../../Analysis/banach-spaces/duality-and-weak-topologies/james-compactness-support/duality/canonical-bidual-isometry.md)

## Sources

- R. G. Bartle, N. Dunford and J. Schwartz, Weak Compactness and Vector Measures, Canadian Journal of Mathematics 7 (1955), 289–305. [Source edition](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00030406). §2, simple-integral estimate, p. 295; the real dual semivariation convention.
