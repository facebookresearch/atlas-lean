# Residues of gamma at the nonpositive integers

Let $\Gamma$ be Euler’s gamma function, given by $\int_0^\infty e^{-x}x^{s-1}\,dx$ for $\operatorname{Re}s>0$ and continued meromorphically from that half-plane. Its only poles are $0,-1,-2,\ldots$, and it is holomorphic everywhere else. Each pole is simple and, for every integer $n\ge0$,

$$
\operatorname{Res}_{s=-n}\Gamma(s)=\frac{(-1)^n}{n!}.
$$

Thus the coefficient of $(s+n)^{-1}$ is nonzero and there are no higher negative powers at $-n$.

## Depends on

- [Meromorphic function on a region](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/meromorphic-function-on-a-region.md)
- [Multiplicity of a pole](../../../complex-analysis/entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/pole-mult.md): simple means pole multiplicity one.
- [Residue of a function at a point](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/residue.md): the residue at each indicated point.
- [Principal part with finitely many coefficients](../../../complex-analysis/entire-functions/mittag-leffler-theorem/principal-part.md): the negative-power terms at a pole.

## Proof depends on

- [The upper tail of the gamma integral is entire](entire-upper-tail-of-the-gamma-integral.md): contributes to the holomorphic remainder at each pole.
- [A series and integral representation of the gamma function](series-and-integral-representation-of-the-gamma-function.md): isolate the term with denominator $s+n$.
- [A dominated series of holomorphic functions is holomorphic](../../../complex-analysis/cauchy-theory/holomorphic-sum-of-dominated-series.md): the remaining summands have a holomorphic sum near the chosen pole.
- [Residue sub inv](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residues/residue-sub-inv.md): the reciprocal linear factor with coefficient one has residue one.
- [Residue const mul](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residues/residue-const-mul.md): the coefficient scales the residue.
- [Residue eq zero of eventually differentiable At](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residues/residue-eq-zero-of-eventually-differenti.md): the holomorphic remainder has residue zero.
- [The residue is additive](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residues/residue-add.md): add the singular term and the holomorphic remainder.

## Sources

- Dan Romik, [*Complex Analysis Lecture Notes*](https://danromik.com/resources/teaching/data/uploads/teaching/math205a-2020/complex-analysis-2020.pdf#page=43), MAT 205A, revision of May 14, 2020, §14, Theorem 31(9), printed p. 40; continuation by the recurrence on pp. 41–42 and the alternative series argument on p. 42.
