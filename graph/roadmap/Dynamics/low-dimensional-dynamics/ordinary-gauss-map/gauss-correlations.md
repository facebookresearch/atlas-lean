# Correlations and the absolutely continuous Gauss law

With every digit weight equal to one, the inverse-branch sum $L=L_{\mathbf 1}$ relates two Lipschitz tests: one is composed with the Gauss map $G$, while the other is acted on by $L$. The fixed function gives the density of a strongly mixing probability. Write $m=dx$ on $I=[0,1]$, $h(x)=1/[(1+x)\log 2]$ and $\mu=h\,dm$.

## Expansion

- Let $X$ be the complex scalar Lipschitz space on $I$ for the log metric. For $F,g\in X$ and $n\ge1$, branch substitution gives $\int (F\circ G^n)g\,dm=\int F L^ng\,dm$.

- The fixed function satisfies $Lh=h$ and $\int h\,dm=1$. The unit-weight splitting on $X$ is $X=\mathbb C h\oplus X'$, with $X'$ invariant and the restriction of $L$ to $X'$ of spectral radius less than one.

- The Gauss probability is strongly mixing: for Borel $A,B\subseteq I$, $\mu(A\cap G^{-n}B)\to\mu(A)\mu(B)$.

- If $\nu$ is a $G$-invariant probability on $I$ and $\nu\ll m$, then $\nu=\mu$.

**Transfer proof.** Write $g=t h+u$ with $u\in X'$. Testing with $F=1$ preserves the integral on $X$. Since $L^nu\to0$ on the complementary space, $\int u\,dm=\int L^nu\,dm\to0$. As $\int h\,dm=1$, the coefficient of $h$ is $t=\int g\,dm$. For $g=hf$ and $f,F\in X$, the testing identity now gives convergence of the correlation to the product of the two means.

To pass to Borel events, approximate each indicator in $L^1(\mu)$ by Lipschitz tests valued in $[0,1]$: $h$ is bounded, and continuous approximants can be interpolated and clipped. Invariance controls the future-test error uniformly in $n$, so the sum of the two approximation errors bounds the error in the joint integral. This proves mixing without applying $L$ to the indicators. For uniqueness, $h$ is bounded below by a positive constant, so $\nu\ll m$ implies $\nu\ll\mu$. An invariant probability absolutely continuous with respect to the ergodic probability $\mu$ equals it.

**Cylinder proof of mixing.** Distortion and approximation by equal-depth cylinders bound the liminf and limsup of $\mu(A\cap G^{-n}B)$ between $c\mu(A)\mu(B)$ and $C\mu(A)\mu(B)$. Put $S=G\times G$ and $\rho=\mu\otimes\mu$. Multiplying the lower bounds for the two coordinates gives $\liminf_n\rho(P\cap S^{-n}Q)\ge c^2\rho(P)\rho(Q)$ on rectangle pairs, then by addition on finite disjoint unions. These unions form an algebra generating the Borel sets of the square. Approximate both $P$ and $Q$ in the finite measure $\rho$ by that algebra; invariance controls the error for $S^{-n}Q$ uniformly in $n$. For invariant $Q$ modulo null sets, take $P=Q^c$. The left side vanishes, so $\rho$ is ergodic.

The graph law $\eta_n=(x\mapsto(x,G^n x))_*\mu$ records two observations of the same orbit, not two independent samples from $\mu$. It is $S$-invariant because the powers of $G$ commute and $G$ preserves $\mu$. The compact square $I^2$ itself witnesses uniform tightness. Prokhorov gives compact weak closure; the weak topology on probabilities on this compact metric square is metrizable, so every subsequence has a weakly convergent subsequence.

Both marginals of a weak limit $\eta$ are $\mu$ by continuity of the projections. The discontinuities of $S$ lie on countably many coordinate lines, null for $\eta$ since $\mu$ has no atoms. A bounded continuous test composed with $S$ is thus continuous almost everywhere for $\eta$, so invariance passes to the limit. Interval rectangles also have $\eta$-null boundary. Portmanteau gives convergence of their masses and passes the upper bound to $\eta$. Additivity on finite disjoint unions and the monotone class theorem give $\eta\le C\rho$ on all Borel sets. As $\eta$ is invariant and $\rho$ is ergodic, $\eta=\rho$. This identifies every subsequential graph limit. Approximating $A$ and $B$ in their common marginal $\mu$ by finite unions of intervals gives mixing for arbitrary Borel events, without a rate.

The [finite-time cylinder estimate](gauss-cylinder-approximation-bounds.md) makes the symmetric-difference error in the first step of the cylinder proof explicit. Product ergodicity and weak-limit identification are separate steps; the transfer proof uses the unit-weight spectral splitting.

## Depends on

- [Inverse intervals and distortion](inverse-intervals.md)
- [A spectral gap for weighted Gauss branches](weighted-spectrum.md)
- [Strong mixing](../../ergodic-theory/mixing/is-mixing.md)
- [Gauss correlation bounds with cylinder approximation error](gauss-cylinder-approximation-bounds.md)

## Proof depends on

- [Continuous approximation on a compact interval](../../../MeasureTheory/lp-spaces/dense-subspaces-of-lp-spaces/exists-continuous-vanishing-endpoints-e.md)
- [One-dimensional substitution with absolute Jacobian](../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md)
- [Monotone convergence for the branch sums](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)
- [The fixed function at unit weights](../../../NumberTheory/continued-fractions-expansions/part-01/gauss-kuzmin-wirsing-operator/is-eigenvalue-one.md)
- [Prokhorov’s theorem for tight families of probabilities (cylinder proof)](../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)

## Sources

- Orsay, *Dynamical Systems 2026*, [TD 04, exercise sheet](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD04_2026.pdf), p. 2, Gauss problems 4–5; [worked solutions](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD04_2026_corr.pdf), p. 6: the telescoping fixed function, the transfer identity for two tests in $X$, and the splitting used for mixing and absolutely continuous uniqueness.
- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27 preliminary notes, build of 27 November 2026, §6.2.3, pp. 156–157, Proposition 6.10, Lemma 6.11, (72)–(73) and Affirmations 1–3; the proof uses Lemma 5.2 (p. 126) and Exercise E.14 (p. 67). Yves Benoist and Frédéric Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §6.3.4, pp. 52–53, Proposition 6.10 and Lemmas 6.11–6.14 (the cylinder proof of mixing).
- Mathlib’s [continuity-set lemma](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Portmanteau.lean#L350 "MeasureTheory.ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto") applies to rectangles whose boundary has zero limiting mass. Its [ergodic-probability lemma](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/Ergodic/Extreme.lean#L90 "Ergodic.eq_of_absolutelyContinuous") identifies an invariant probability absolutely continuous with respect to an ergodic probability.
