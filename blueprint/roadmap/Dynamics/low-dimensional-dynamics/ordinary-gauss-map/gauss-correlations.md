# Correlations and the absolutely continuous Gauss law

When every digit has weight one, the branch sum $L=L_{\mathbf 1}$ transports Lebesgue densities under the Gauss map $G$. Its eigenfunction and its eigenfunctional play different roles: the former gives the shape that survives under iteration, the latter the amount of mass in that shape. Write $m=dx$ on $I=[0,1]$, $h(x)=1/[(1+x)\log 2]$ and $\mu=h\,dm$.

## Expansion

- For $g\in L^1(m)$, bounded Borel $F$ and $n\ge1$, the transfer identity is $\int (F\circ G^n)g\,dm=\int F L^ng\,dm$. Substitution on the countably many branches gives the identity first on nonnegative functions; integral preservation and positivity give the contraction on $L^1(m)$, where the series is interpreted almost everywhere.
- On complex scalar Lipschitz functions the leading projection of $L$ is $g\mapsto h\int g\,dm$. The telescoping fixed function normalises to $\int h\,dm=1$; testing the transfer identity with $F=1$ identifies the left eigenfunctional and hence the complementary hyperplane $\int g\,dm=0$.
- For $f$ Lipschitz in the log metric, $F$ bounded Borel and $n\ge1$, the correlation $\int f(F\circ G^n)\,d\mu-(\int f\,d\mu)(\int F\,d\mu)$ is bounded in modulus by $Cq^n\|f\|_{\mathrm{Lip}}\|F\|_\infty$, with $q$ from the weighted gap and $C$ independent of $f,F,n$. Apply the norm estimate to the past density $hf$. No regularity of the future test is needed.
- For each fixed $g\in L^1(m)$ one has $L^ng\to h\int g\,dm$ in $L^1(m)$. Approximate $g$ by Lipschitz functions in $L^1$ and use contractivity on the approximation error. This gives no exponential rate on the unit ball of $L^1$.
- The Gauss law is strongly mixing: for Borel $A,B$, $\mu(A\cap G^{-n}B)\to\mu(A)\mu(B)$. Use $g=h\mathbf 1_A$ and $F=\mathbf 1_B$; the fixed-density limit, not a Lipschitz bound for indicators, applies.
- If $\nu$ is a $G$-invariant probability on $I$ and $\nu\ll m$, then $\nu=\mu$: its integrable density is fixed by $L$ and has mass one. Singular invariant probabilities remain possible, for example the point mass at the positive root of $x^2+x=1$.

There is also a cylinder proof of mixing. Distortion for a fixed initial cylinder and invariance give lower and upper bounds by positive constant multiples of $\mu(A)\mu(B)$ for the liminf and limsup of $\mu(A\cap G^{-n}B)$; approximate $A$ by unions of equal-depth cylinders. On the square the lower bound on rectangles gives ergodicity of $\mu\otimes\mu$ by approximation. A weak limit of $(x\mapsto(x,G^n x))_*\mu$ is invariant: both marginals are $\mu$, so the discontinuity lines of $G\times G$ are null for the limit. The upper bound on rectangles with null boundary then dominates the limit by a constant times $\mu\otimes\mu$. An invariant probability absolutely continuous with respect to an ergodic probability equals it. This identifies the graph limit without a rate; it does not classify all invariant couplings.

## Depends on

- [Inverse intervals and distortion](inverse-intervals.md)
- [A spectral gap for weighted Gauss branches](weighted-spectrum.md)
- [Strong mixing](../../ergodic-theory/mixing/is-mixing.md)

## Proof depends on

The graph-limit argument uses the continuity-set and ergodic-probability lemmas cited below; they concern the alternative proof, not the operator-norm estimate.

- [Continuous approximation on a compact interval](../../../MeasureTheory/lp-spaces/dense-subspaces-of-lp-spaces/exists-continuous-vanishing-endpoints-e.md) (linear interpolation then gives Lipschitz approximants).
- [One-dimensional substitution with absolute Jacobian](../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md)
- [Monotone convergence for the branch sums](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)
- [The fixed function at unit weights](../../../NumberTheory/continued-fractions-expansions/part-01/gauss-kuzmin-wirsing-operator/is-eigenvalue-one.md)

## Sources

- For the graph-limit proof: Mathlib’s [continuity-set lemma](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Portmanteau.lean#L350 "MeasureTheory.ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto") applies to rectangles whose boundary has zero limiting mass. Its [ergodic-probability lemma](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/Ergodic/Extreme.lean#L90 "Ergodic.eq_of_absolutelyContinuous") applies to an invariant graph limit absolutely continuous with respect to the ergodic product law.
- Orsay, *Dynamical Systems 2026*, [TD 04, problem sheet](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD04_2026.pdf), p. 2, Gauss problems 4–5; [TD 4, worked sheet](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD04_2026_corr.pdf), p. 6, the transfer identity and splitting. The approximation above extends the Lipschitz calculation to integrable densities.
- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27 notes, §6.2.3, pp. 156–157, Proposition 6.10 and (72)–(73); Yves Benoist and Frédéric Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §6.3.4, pp. 52–53, Proposition 6.10 and Lemmas 6.11–6.14 (the cylinder argument).
