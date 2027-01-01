# Testing either resolvent tail at one point

Let $H_0=-\Delta$ with domain $H^2(\mathbb R^n)$ in complex $L^2(\mathbb R^n)$, $n\ge 1$. Let $V$ multiply by a real measurable function $v$ on $D(V)=\{u\in L^2:vu\in L^2\}$. Assume $D(H_0)\subseteq D(V)$ and that for some $0\le a<1$ and $b\ge 0$,

$$
\|Vu\|_2\le a\|H_0u\|_2+b\|u\|_2\qquad (u\in D(H_0)).
$$

For $z\in\rho(H_0)$ write $R_0(z)=(H_0-zI)^{-1}$. For $r\ge 0$ let $\chi_r$ multiply by $\mathbf 1_{\{|x|\ge r\}}$ and define the input and output tails using the operator norm:

$$
h_1(r;z)=\|V R_0(z)\chi_r\|,\qquad h_2(r;z)=\|\chi_r V R_0(z)\|.
$$

At every such $z$, $h_1(\cdot;z)$ is Lebesgue integrable on $[0,\infty)$ if and only if $h_2(\cdot;z)$ is. If either tail is integrable at one $z_0\in\rho(H_0)$, both are integrable at every $z\in\rho(H_0)$. The equivalence concerns integrability in the radius, not equality of the norms at a given radius.

## Depends on

- [Short-range condition from exterior resolvent tails](short-range-condition-from-exterior-resolvent-tails.md)
- [Relative operator bound](../relative-bounds-and-compact-resolvent-products/relative-operator-bound.md)

## Proof depends on

- [Smooth separation of disjoint closed sets](../../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/smooth-partition-of-unity/smooth-separation-of-disjoint-closed-sets.md): separate $|x|\le 1/2$ from $|x|\ge 1$.
- [Replacing exterior indicators by smooth cutoffs](replacing-exterior-indicators-by-smooth-cutoffs.md): pass between the tests on each side of $V R_0(z)$.
- [Commutator estimate for smooth resolvent tails](commutator-estimate-for-smooth-resolvent-tails.md): use the one-step bound for the implication from input to output.
- [Two-scale estimate for the smooth input tail](two-scale-estimate-for-the-smooth-input-tail.md): for the reverse implication, use the output terms at $r$ and $r/2$ and the inverse-square weight on the input term at $r/4$.
- [Almost everywhere bound for a multiplication operator](../../../integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-apply-le-of-ae-bound.md): bound the smooth cutoff uniformly in the radius.
- [The sum of two integrable functions is integrable](../../../../../MeasureTheory/integration/integrability-of-sums-and-constant-multiples/integrable-add.md)
- [Submultiplicativity of the operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md): to change the point on the output side, use the first resolvent identity in the order $R_0(z)-R_0(z_0)=(z-z_0)R_0(z_0)R_0(z)$, as in (2.84).
- [Integrability of a constant left multiple](../../../../../MeasureTheory/integration/integrability-of-sums-and-constant-multiples/integrable-const-mul.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=301), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §12.3, (12.29)–(12.30), Lemma 12.7 and its smooth-cutoff argument, p. 289; §2.2, (2.22), p. 68; §6.1, (6.1), p. 157; §7.3, (7.31), p. 198; §10.1, (10.1) and the real potential, p. 257. For the resolvent convention and the sign in the difference identity see [§2.4, (2.69)–(2.71), p. 83 and (2.84), p. 85](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=97).
- Pinned Physlib, [first resolvent identity for partial linear maps](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/SpectralTheory/Basic.lean#L852-L882 "LinearPMap.resolvent_sub'"): take the parameters in the order $z_0,z$ for the product $R_0(z_0)R_0(z)$.
- Pinned Mathlib: [positive dilations on a half-line](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntegralEqImproper.lean#L1287-L1294), [integrability of powers at infinity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/ImproperIntegrals.lean#L136-L142) and [comparison with an integrable majorant](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/L1Space/Integrable.lean#L91-L99).
