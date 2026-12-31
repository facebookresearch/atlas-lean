# An integral eigensystem matching the curve with control at three

Let $W$ be a semistable integral Weierstrass model with $\Delta(W)\ne0$. Assume that $W[3]$, the subgroup of $W(\overline{\mathbb Q})$ killed by $3$, is nonzero and has no nonzero proper Galois-stable $\mathbb F_3$-subspace.

There are a positive integer $N$ and a sequence $a:\mathbb N\to\mathbb Z$ satisfying all the following conditions at once. Write $\chi$ for the quadratic character modulo three.

- The weight-two cusp forms on $\Gamma_0(N)$ with integer width-one Fourier coefficients span all of $S_2(\Gamma_0(N))$ over $\mathbb C$.
- $a_1=1$ and $a_{pn}+e_p a_{n/p}=a_p a_n$ for every prime $p$ and $n\ge0$. Here $e_p=0$ for $p\mid N$ and $e_p=\chi(p)$ otherwise, and $a_{n/p}$ is read as zero when $p\nmid n$.
- Some weight-two cusp form on $\Gamma_0(N)$ has integer width-one Fourier coefficients congruent modulo three, at every index, to the coefficients of

    $$\left(\sum_{n\ge0}a_nX^n\right)\left(1+6\sum_{m\ge1}\left(\sum_{d\mid m}\chi(d)\right)X^m\right).$$

- For every prime $\ell\ne3$ dividing neither $N$ nor $\Delta(W)$, the difference $a_\ell-(\ell+1-\#W(\mathbb F_\ell))$ is divisible by $3$, counting the point at infinity on the reduced equation.
- No prime $q\ne3$ has $q^3\mid N$. If $9\mid N$, then $W[3]^{I_A}=0$ for every valuation subring $A$ of $\overline{\mathbb Q}$ over $3$, where $I_A$ is its inertia group.

## Depends on

- [Semistable integral equations](../frey-curves/is-semistable-model.md)
- [Galois action on torsion](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md)
- [Frobenius traces](../../elliptic-curves-over-finite-fields/point-counts-and-frobenius-traces/frobenius-trace.md)
- [Valuation subrings over a prime](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/lies-over-prime.md)
- [Inertia in the absolute Galois group](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/inertia-and-roots-of-unity/inertia-subgroup-in.md)
- [Width-one Fourier coefficients](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/q-coeff.md)
- [Integral lattice of cusp forms](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/int-lattice.md)
- [Formal Hecke eigensystems](../../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-algebras-and-deformation-rings/formal-hecke-operators-and-reduction-modulo-3-of/is-eigensystem.md)
- [Quadratic character modulo three](../../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-algebras-and-deformation-rings/formal-hecke-operators-and-reduction-modulo-3-of/chi-neg-three.md)
- [Product with the Eisenstein series](../../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-algebras-and-deformation-rings/formal-hecke-operators-and-reduction-modulo-3-of/bridge-product.md)
- [Realization in the integral lattice](../../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-algebras-and-deformation-rings/formal-hecke-operators-and-reduction-modulo-3-of/is-lattice-realized.md)

## Proof depends on

- [A surjective representation matching the good traces](surjective-mod-three-representation-with-good-traces.md)
- [Inertia images at all primes away from three for matching semistable traces](inertia-images-at-all-primes-away-from-three-for-matching-semistable-traces.md)
- [Inertia image at three in the presence of a fixed point](inertia-image-at-three-from-a-fixed-point.md)
- [An explicit section of reduction](explicit-section-of-reduction-modulo-three.md)
- [Weight-one traces with level control away from three](weight-one-traces-at-a-tame-level.md)
- [Weight-one traces with exactly one factor of three](weight-one-traces-with-one-factor-of-three.md)
- [Integral spanning in weight two](integral-spanning-in-weight-two.md)
- [Conversion to an integral eigensystem](weight-one-to-integral-eigensystem-modulo-three.md)
- [Existence of a valuation and Frobenius](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/frobenius-exists/exists-is-frobenius-at-rat.md)

## Remarks

The source's claims beyond the statement above. The [case split](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FLT_No2BridgeWiring_weightOneNewformExists_levelAtThree_not_cube_dvd.lean#L107-L164) tests whether **some** inertia group above three fixes a nonzero point. If so, its image has order two, and the weight-one realization with exactly one factor of three gives a level not divisible by nine. Otherwise the fixed spaces already vanish, and the [construction controlling prime cubes away from three](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FLT_No2BridgeWiring_weightOneNewformExists_not_cube_dvd.lean#L91-L137) suffices. In both cases the section property identifies the reduced lifted traces with the traces modulo three to be matched by the integer sequence.

## Sources

- Anthropic, *Fermat's Last Theorem in Lean 4*, [simultaneous conditions](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_FLT_No2BridgeWiring_weightOneNewformExists_levelAtThree_not_cube_dvd.lean#L62-L75), [verification](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/README.md#how-it-was-verified).
- [Spanning and lattice realization](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_CuspForm_IntegralLattice.lean#L11-L30), [formal recurrence](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FormalHecke_Eigensystem.lean#L10-L12) and [Eisenstein coefficients](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_ModularForm_EisensteinChiNegThree.lean#L7-L17).
