# Rates on separated observables

Suppose that a statistic of a probability-preserving map has small correlation with an observation made $n$ steps earlier. Reading both observations through a factor map leaves the correlation unchanged. Observing two independent systems together has a different effect: for tests that separate the variables, the **uncentred** moments multiply, not the correlations. Subtracting the limiting moment gives a rate on a dense space of product observables.

We start with discrete time; item 8 uses the same estimates on the real clock of a flow. Use real functions modulo almost-everywhere equality. Write $\mu f=\int f\,d\mu$. For a measurable $T:X\to X$ preserving the probability $\mu$, set

$$
a_n(f,g)=\mu((f\circ T^n)g),\qquad a_\infty(f,g)=(\mu f)(\mu g),\qquad c_n=a_n-a_\infty .
$$

The subscript $\infty$ denotes the proposed limiting value, not an assumption that the limit exists. The coefficient $c_n$ is signed. A decay envelope $r(n)\ge 0$ bounds its **absolute value**; it does not replace the integrand by its absolute value. For real linear test spaces, a one-sided upper bound for every pair also bounds the negative sign, by testing $(-f,g)$. This is not probabilistic $\psi$-mixing: that coefficient takes a supremum of $|P(A\cap B)/(P(A)P(B))-1|$ over positive-probability events in specified, separated past and future sigma-algebras. Here there is no such pair of sigma-algebras and the normalisation is by function norms.

## Expansion

1. **Class estimate.** For a normed linear subspace $E\subset L^2(\mu)$ dense in the $L^2$ norm, convergence on $L^2$ and strong mixing under the estimate $|c_n(f,g)|\le Cr(n)\|f\|_E\|g\|_E$ for all $f,g\in E$ and $n\ge 0$, with one finite $C$ and $r(n)\ge 0$ tending to zero. The uniform $L^2$ bound is $2\|f\|_2\|g\|_2$, not a transfer of the rate to the $L^2$ norm.
2. **Pullback of correlations.** Let $S:Y\to Y$ preserve the probability $\nu$ and let $p:X\to Y$ be measurable with $p_*\mu=\nu$ and $p\circ T=S\circ p$ almost everywhere. Equality of the two moments $a_n$ and $a_\infty$ on $Y$ with their respective counterparts on $X$ at $p^*f=f\circ p$ and $p^*g=g\circ p$ for $f,g\in L^2(\nu)$. The isometry statement ([Pullback by a measure-preserving map is an isometry on $L^p$](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/pullback-by-a-measure-preserving-map-is-an-isometry.md)) for $p^*:L^2(\nu)\to L^2(\mu)$ requires no surjectivity.
3. **Descent in the test norms.** The estimate on a normed dense $F\subset L^2(\nu)$ with envelope $r$ and constant $CK^2$, under $p^*F\subset E$ and the separate hypothesis $\|p^*f\|_E\le K\|f\|_F$. No comparison of either test norm with the $L^2$ norm is assumed.
4. **Product test norm.** Let $E,E'$ be dense test spaces with $\|f\|_2\le M\|f\|_E$ and $\|u\|_2\le M'\|u\|_{E'}$. Let $V$ be the finite span of $(f\boxtimes u)(x,y)=f(x)u(y)$ in $L^2(\mu\otimes\nu)$. Define $\|H\|_\pi$ as the infimum of $\sum_i\|f_i\|_E\|u_i\|_{E'}$ over finite representations $H=\sum_i f_i\boxtimes u_i$ almost everywhere. Targets: the norm laws, $\|f\boxtimes u\|_2=\|f\|_2\|u\|_2$, $\|H\|_2\le MM'\|H\|_\pi$, density of the rectangle span and of $V$, injectivity of evaluation $E\otimes E'\to V$, and identification with the algebraic projective norm rather than the ambient Hilbert norm.
5. **Pure tests.** On $(X\times Y,\mu\otimes\nu,T\times S)$ take $H=f\boxtimes u$, $J=g\boxtimes v$. Unprimed moments refer to $(f,g)$ and primed moments to $(u,v)$. Targets: factorization of the uncentred moments, the identity $c_n^{\rm prod}(H,J)=a_na'_n-a_\infty a'_\infty=c_na'_n+a_\infty c'_n$, and the bounds on each uncentred moment by the corresponding pair of $L^2$ norms. For input estimates $(C,r)$ and $(C',r')$ with the embeddings in item 4, the target bound is $|c_n^{\rm prod}(H,J)|\le b(n)\|f\|_E\|g\|_E\|u\|_{E'}\|v\|_{E'}$, where $b(n)=C(M')^2r(n)+C'M^2r'(n)$. A common envelope is not squared.
6. **Finite sums.** The bound $|c_n^{\rm prod}(H,J)|\le b(n)\|H\|_\pi\|J\|_\pi$ for all $H,J\in V$, and the same rate up to a constant for an equivalent norm.
7. **Completion.** A bounded linear extension $I:\widehat V_\pi\to L^2(\mu\otimes\nu)$ of the inclusion to the projective completion, the estimate for $Ih,Ij$ with the norms of the lifts $h,j$, and the estimate on the image with the quotient norm of $\widehat V_\pi/\ker I$. Neither injectivity nor surjectivity of $I$ is required.
8. **Real times.** Let $T_t,S_t$ be jointly measurable probability-preserving actions of $(\mathbb R,+)$, with identity at zero and $T_{s+t}=T_s\circ T_t$, and likewise for $S$. Use $a_t(f,g)=\mu((f\circ T_t)g)$ and absolute correlation estimates at every real $t\ge 0$ with envelopes tending to zero at positive infinity. For a measured factor as in item 3 with $p\circ T_t=S_t\circ p$ almost everywhere at each fixed time, the target rate on $F$ is $CK^2r(t)$, without a common conull set. For the independent product flow under item 4's embeddings, the bound is $[C(M')^2r(t)+C'M^2r'(t)]\|H\|_\pi\|J\|_\pi$, also with the corresponding lift norms on the completion. These are pointwise estimates, not time averages or consequences of integer-time control alone.
9. **Mixing times ergodic.** In discrete time, ergodicity of $T\times S$ for strongly mixing $T$ and ergodic $S$, and under the weaker hypothesis that the Cesàro averages of the absolute centred two-event correlations of $T$ tend to zero. No invertibility is assumed. The correlation target on the product is convergence to zero of the signed Cesàro means for every pair of events.
10. **Two ergodic inputs.** Failure of ergodicity for the independent square of the uniform two-point flip and for the independent square of an irrational circle rotation with Haar probability; so ergodicity of both inputs cannot replace weak mixing of one in the product theorem.

## Depends on

- [Weakly mixing automorphism](../../genericity-of-weak-mixing/is-weakly-mixing.md)
- [Law of a random element](../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Strong mixing](../is-mixing.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Centered correlation of two observables](centered-observable-correlation.md)

## Proof depends on

- [Birkhoff pointwise ergodic theorem (ergodic case)](../../ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md)
- [Bounded convergence theorem](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/bounded-convergence-theorem/tendsto-integral-of-bounded-convergence.md)
- [Change of variables formula for expected values](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md)
- [Expectation of a product of independent functions factors](../../../../Probability/laws-of-large-numbers/kolmogorov-s-three-series-theorem/three-series-theorem/integral-mul-of-indep-comp.md)
- [Almost-everywhere semiconjugacy passes to iterates](../../kolmogorov-sinai-entropy/iterate-comp-ae-eq.md)
- [Koopman operator](../../ergodic-theorems-and-averages/von-neumann-mean-ergodic-theorem/koopman.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Dynkin's π–λ theorem](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Simple functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-simple-functions-in-lp/lp-simple-functions-dense.md)
- [$L^p$ is complete for $1 \le p \le \infty$](../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md)
- [Correlation convergence on dense tests implies strong mixing](dense-tests-imply-mixing.md)
- [Pullback by a measure-preserving map is an isometry on $L^p$](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/pullback-by-a-measure-preserving-map-is-an-isometry.md): the $L^2$ pullback in item 2.

## Sources

- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), preliminary M2 course, 2026–27, §§3.1–3.2, pp. 80–85; E.25 and E.27(3), pp. 91–93, solutions pp. 95–96 and 99–100. E.27 states the common-envelope estimate on finite sums; the two-envelope formula and the assertion about their completion above follow from the displayed bounds.
- Frédéric Paulin, [*Introduction aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_SysDynM2.pdf), preliminary M2 course, 2022–23, E.14 and E.16, pp. 60–61, solutions pp. 63–64 and 66–67. Both courses pose the transfer estimates for maps and flows; the worked calculation uses integer times.
- Université Paris-Saclay, M2 AAG et MdA, *TD 3*, 2024–25, [French](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD3_TheoErg2024.pdf) and [English](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD3_TheoErg2024_en.pdf), exercise 1, p. 1 (what data are needed on a factor map).
- Yves Benoist and Frédéric Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §6.1, Proposition 6.1, pp. 45–46; E.6.32(1–3), pp. 54–55 and solution p. 57 (separated tests, mixed-strength product and the irrational rotation square). The same estimate with an absolute Cesàro error gives the weak-mixing variant; the two-point flip is its finite counterexample to dropping that hypothesis.
