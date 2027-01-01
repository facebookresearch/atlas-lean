# The Schrödinger form of an $L^p$ potential on the line is closed

Let $1 \le p \le \infty$, and let $W$ be a real function in $L^p(\mathbb R)$, not necessarily nonnegative. On the space $H^1(\mathbb R)$ of the complex $L^2$ functions with weak derivative in $L^2$ let

$$
\langle v, u \rangle = \int_{\mathbb R} \overline v\, u, \qquad q_W(v, u) = \int_{\mathbb R} \overline{v'}\, u' - \int_{\mathbb R} W\, \overline v\, u .
$$

The last integral converges, since $\overline v u$ is integrable and bounded. The form $q_W$ is Hermitian, and its domain $H^1(\mathbb R)$ is dense in $L^2(\mathbb R)$. It is bounded from below and closed: there is a real number $m$ with

$$
q_W(u, u) \ge m \langle u, u \rangle \qquad \text{for all } u \in H^1(\mathbb R)
$$

for which the shifted form norm $\left( q_W(u, u) + (1 - m) \langle u, u \rangle \right)^{1/2}$ is equivalent to the norm $\left( \langle u', u' \rangle + \langle u, u \rangle \right)^{1/2}$ of $H^1(\mathbb R)$, and $H^1(\mathbb R)$ is complete in both norms.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): $H^1(\mathbb R)$ is $W^{1,2}(\mathbb R)$, applied to real and imaginary parts.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Shifted norm of a semibounded Hermitian form](../../spectral-theory/partial-hilbert-operators/quadratic-forms-and-friedrichs-extension/shifted-norm-of-a-semibounded-form.md)
- [Closability and closure of a semibounded quadratic form](../../spectral-theory/partial-hilbert-operators/quadratic-forms-and-friedrichs-extension/closure-of-a-semibounded-form.md)
- [Equivalent norms](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/equivalent-norms.md)

## Proof depends on

- [Supremum and endpoint traces from the two interval Sobolev norms](../../../function-spaces/sup-norm-bounds-by-derivatives-on-an-interval/interval-sup-norm-from-sobolev-mass-and-derivative.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Hölder's inequality with an essentially bounded factor](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/e-lp-norm-le-e-lp-norm-mul-e-lp-norm-top.md)
- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)
- [Comparison of $L^p$ seminorms for $p \le q$](../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/e-lp-norm-le-e-lp-norm-mul-rpow-measure-univ.md)
- [Whole-line potential form from unit-interval masses](../../compact-and-fredholm/resolvent-differences-for-line-potentials/whole-line-potential-form-from-unit-interval-masses.md)
- [Completeness of Sobolev spaces on open domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md)

## Sources

- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., Graduate Studies in Mathematics 157, American Mathematical Society (2014), <https://doi.org/10.1090/gsm/157>, as read in the author's online edition: §9.7, (9.118), p. 250, for the form domain $H^1(\mathbb R)$; §9.7, Lemma 9.33 with (9.121), p. 250, and its proof, p. 251, for real potentials $q$ with $\sup_{n \in \mathbb Z} \int_n^{n+1} |q| < \infty$, whose forms have relative form bound zero; §6.5, Theorem 6.24 and its proof, p. 175, for the lower bound, the equivalent form norms and closedness.
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpSeminorm/CompareExp.lean#L65-L67 "MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ"), for Lebesgue measure restricted to $[n, n+1]$, and [MeasureTheory.eLpNorm_mono_measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpSeminorm/Basic.lean#L742-L743 "MeasureTheory.eLpNorm_mono_measure"), for the passage from this measure to Lebesgue measure on $\mathbb R$. Together they give $\int_n^{n+1} |W| \le \|W\|_{L^p([n, n+1])} \le \|W\|_{L^p(\mathbb R)}$, which puts $W$ in that class.
