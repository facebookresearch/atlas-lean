# Replacing exterior indicators by smooth cutoffs

Let $H_0=-\Delta$ with domain $H^2(\mathbb R^n)$ in complex $L^2(\mathbb R^n)$, $n\ge 1$, and let $V$ be a real potential multiplier with $D(H_0)\subseteq D(V)$ and relative $H_0$-bound less than one. Fix $z\in\rho(H_0)$ and put $R_0(z)=(H_0-zI)^{-1}$. For a cutoff multiplier $M$ write

$$
N_1(M)=\|V R_0(z) M\|,\qquad N_2(M)=\|M V R_0(z)\|
$$

in the operator norm. Use the multipliers $\chi_r(x)=\mathbf 1_{\{|x|\ge r\}}$ for $r\ge 0$ and $\phi_r(x)=\phi(x/r)$ for $r>0$, where $\phi:\mathbb R^n\to[0,1]$ is smooth, zero on $|x|\le 1/2$ and one on $|x|\ge 1$.

For each $j\in\{1,2\}$ separately, the following are equivalent:

- $r\mapsto N_j(\chi_r)$ is Lebesgue integrable on $[0,\infty)$.
- $r\mapsto N_j(\phi_r)$ is Lebesgue integrable on $[1,\infty)$.

## Depends on

- [Short-range condition from exterior resolvent tails](short-range-condition-from-exterior-resolvent-tails.md)
- [Smooth exterior resolvent tails](smooth-exterior-resolvent-tails.md)
- [Relative operator bound](../relative-bounds-and-compact-resolvent-products/relative-operator-bound.md)

## Proof depends on

- [Product of multiplication operators](../../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm-mul.md): compare the smooth cutoff with the exterior indicators at $r$ and $r/2$ on the same side of the product.
- [Almost everywhere bound for a multiplication operator](../../../integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-apply-le-of-ae-bound.md)
- [Submultiplicativity of the operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md)
- [Measurability of nondecreasing functions](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/monotone-measurable.md): use the reversed order for the indicator tails, not for an arbitrary smooth cutoff.
- [Continuous maps are Borel measurable](../../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md): for the smooth tails, use continuity in the radius. On a compact interval of positive radii, consider the scaled cutoffs on the closed ball of radius equal to the upper endpoint.
- [Norm bound for multiplication operators on $L^2$](../../../integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-le.md): apply to the difference of two scaled cutoffs.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=301), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §12.3, (12.29)–(12.30) and the first equivalence in the proof of Lemma 12.7, p. 289; §6.1, (6.1), p. 157; §7.3, (7.31), p. 198.
- Pinned Mathlib: [uniform continuity on a compact set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/HeineCantor.lean#L48-L55), [measurability for nonincreasing functions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/BorelSpace/Order.lean#L884-L891), [integrability on a half-line under positive dilation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntegralEqImproper.lean#L1287-L1294) and [integrability of a bounded almost everywhere strongly measurable function on a set of finite measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntegrableOn.lean#L176-L178).
