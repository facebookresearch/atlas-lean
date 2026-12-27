# Residual modularity at three with level and inertia constraints

Let $W$ be an integral Weierstrass equation with $\Delta(W)\ne0$ such that no prime divides both $\Delta(W)$ and $c_4(W)$. Suppose $W[3]$, the points of $W(\overline{\mathbb Q})$ killed by $3$, is nonzero with no nonzero proper $\mathbb F_3$-subspace stable under the absolute Galois group of $\mathbb Q$.

There is a positive integer $M$ for which all three conditions hold:

- $W$ is residually modular modulo three at level $M$, in the sense below.
- $q^3\nmid M$ for every prime $q\ne3$.
- If $9\mid M$, then for each valuation subring $A$ of $\overline{\mathbb Q}$ over $3$ the only $x\in W[3]$ such that $\sigma x=x$ for every element $\sigma$ of the inertia group $I_A$ is $0$. This is a condition on the common fixed space, not a requirement that inertia act trivially.

Residual modularity here means that there exist a weight-two cusp form $f$ on $\Gamma_0(M)$ satisfying the normalized eigenform conditions below and a maximal ideal $\mathfrak m$ containing $3$ in the integral closure $\mathcal O$ of $\mathbb Z$ in $\mathbb C$. Write $c_n$ for the width-one Fourier coefficient of $f$ at index $n\ge0$. For every prime $\ell\ne3$ with $\ell\nmid M$ and $\ell\nmid\Delta(W)$, one has $c_\ell\in\mathcal O$ and

$$c_\ell-\bigl(\ell+1-\#W(\mathbb F_\ell)\bigr)\in\mathfrak m,$$

counting the point at infinity on the reduction. Normalization requires $c_1=1$, $c_{mn}=c_mc_n$ for coprime nonnegative integers $m,n$, and for every prime $p$ and integer $j\ge0$,

$$c_{p^{j+2}}=c_p c_{p^{j+1}}-\begin{cases}p c_{p^j}&p\nmid M,\\0&p\mid M.\end{cases}$$

## Depends on

- [Semistable integral equations](../frey-curves/is-semistable-model.md)
- [Galois action on torsion](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md)
- [Frobenius traces](../../elliptic-curves-over-finite-fields/point-counts-and-frobenius-traces/frobenius-trace.md)
- [Valuation subrings over a prime](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/lies-over-prime.md)
- [Inertia in the absolute Galois group](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/inertia-and-roots-of-unity/inertia-subgroup-in.md)
- [Width-one Fourier coefficients](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/q-coeff.md)

## Proof depends on

- [An integral eigensystem with level and inertia control](integral-eigensystem-with-level-and-inertia-conditions.md)
- [Deligne–Serre lifting in weight two for a formal eigensystem](../../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-algebras-and-deformation-rings/weight-two-eigenforms-congruent-to-a-residual-ei/exists-is-normalized-eigenform-congruent-2.md)

## Remarks

The source's claims beyond the statement above. In the [same-level lift](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_isResiduallyModular_three_and_noInertiaFixedTorsion_and_not_cube_dvd_of_isSemistableModel.lean#L77-L106), the level of the integral sequence $a$ is retained for $f$. At each tested prime $\ell$ the lift gives $c_\ell-a_\ell\in\mathfrak m$, while $a_\ell$ differs from the curve's Frobenius trace by a multiple of $3$. Adding the two differences gives the required congruence in the same ideal.

## Sources

- Anthropic, *Fermat's Last Theorem in Lean 4*, [residual modularity at three](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_WeierstrassCurve_isResiduallyModular_three_and_noInertiaFixedTorsion_and_not_cube_dvd_of_isSemistableModel.lean#L57-L66), [proof route, step 4](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/PROOF-PATH.md#L39-L52) and [verification](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/README.md#how-it-was-verified).
- [Normalization](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FLTPrelim_Modularity.lean#L19-L40), [traces and semistability](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FLTPrelim_Modularity.lean#L70-L86), [residual modularity at a specified level](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FLTPrelim_ModularRep.lean#L75-L80) and [irreducibility](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FLTPrelim_GaloisRep.lean#L66-L77).
- ATLAS, [normalization and integral-model predicates](https://github.com/facebookresearch/atlas-lean/blob/c8a668f8f4bbf35326939a44934fb4f478ea1eb0/library/MathlibExt/AlgebraicGeometry/EllipticCurve/ResidualModularity.lean#L86-L145) and [invariant-subspace criterion](https://github.com/facebookresearch/atlas-lean/blob/c8a668f8f4bbf35326939a44934fb4f478ea1eb0/library/MathlibExt/AlgebraicGeometry/EllipticCurve/PointGaloisAction.lean#L137-L165).
