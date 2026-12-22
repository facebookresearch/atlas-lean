# Weight-one traces with exactly one factor of three in the level

Let $\rho:G_{\mathbb Q}\to\mathrm{GL}_2(\mathbb F_3)$ be a continuous surjective homomorphism from the absolute Galois group of $\mathbb Q$ with mod-three cyclotomic determinant. Let $R=\mathbb Z[\sqrt{-2}]$, and let $\Psi:\mathrm{GL}_2(\mathbb F_3)\to\mathrm{GL}_2(R)$ be any group homomorphism reducing to the identity under $\sqrt{-2}\mapsto-1$ modulo three.

Write $I_A$ for the inertia group of a valuation subring $A$ of $\overline{\mathbb Q}$. Suppose that

- $|\rho(I_A)|=2$ for **some** $A$ over $3$;
- $\gcd(|\rho(I_A)|,q)=1$ for every prime $q\ne3$ and **every** $A$ over $q$.

Then there are a positive level $N$ and a sequence $b:\mathbb N\to R$ such that $3\mid N$, $9\nmid N$, and $q^3\nmid N$ for each prime $q\ne3$, with the following realization at this same $N$:

- $b_1=1$ and $b_{pn}+e_p b_{n/p}=b_p b_n$ for all primes $p$ and integers $n\ge0$, with the second term taken as zero if $p\nmid n$. The factor $e_p$ is zero at primes dividing $N$ and the value of the quadratic character modulo three at all other primes.
- For some ring homomorphism $\iota:R\to\mathbb C$, the $\iota(b_n)$, including $n=0$, are the width-one Fourier coefficients of a weight-one cusp form on $\Gamma_1(N)$.
- If $p\nmid 3N$ is prime, then $b_p=\operatorname{tr}(\Psi(\rho(\sigma)))$ in $R$ for every $A$ over $p$ and every $\sigma\in G_{\mathbb Q}$ stabilizing $A$ and acting by the $p$-th power on its residue field.

## Depends on

- [Valuation subrings over a prime](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/lies-over-prime.md)
- [Inertia in the absolute Galois group](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/inertia-and-roots-of-unity/inertia-subgroup-in.md)
- [Formal Hecke eigensystems](../../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-algebras-and-deformation-rings/formal-hecke-operators-and-reduction-modulo-3-of/is-eigensystem.md)
- [Quadratic character modulo three](../../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-algebras-and-deformation-rings/formal-hecke-operators-and-reduction-modulo-3-of/chi-neg-three.md)
- [Width-one Fourier coefficients](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/q-coeff.md)

## Proof depends on

- [Weight-one trace realization without level control](weight-one-traces-for-a-lift-of-a-surjective-mod-three-representation.md)
- [Existence of a valuation and Frobenius](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/frobenius-exists/exists-is-frobenius-at-rat.md)
- [Frobenius at a prescribed valuation](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/frobenius-exists/exists-is-frobenius-at-of-lies-over-prim.md)

## Expansion

Separate the conductor calculation for the complex lift from the adjustments to its Fourier coefficients. At three, isolate the noncentral image of order two, the dimension of its invariant space and the resulting conductor exponent. Track the exponent again at the final level, not just at the conductor.

## Sources

- Anthropic, *Fermat's Last Theorem in Lean 4*, [order-two refinement](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_LanglandsTunnell_exists_isWeightOneChiNegThreeRealized_not_nine_dvd_not_cube_dvd_of_natCard_inertia_eq_two_of_coprime.lean#L57-L76), [initial form](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_LanglandsTunnell_exists_isWeightOneChiNegThreeRealized_not_nine_dvd_not_cube_dvd_of_natCard_inertia_eq_two_of_coprime.lean#L925-L936), [invariants and conductor at three](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_LanglandsTunnell_exists_isWeightOneChiNegThreeRealized_not_nine_dvd_not_cube_dvd_of_natCard_inertia_eq_two_of_coprime.lean#L1051-L1064), [final level](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_LanglandsTunnell_exists_isWeightOneChiNegThreeRealized_not_nine_dvd_not_cube_dvd_of_natCard_inertia_eq_two_of_coprime.lean#L1184-L1204), [verification](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/README.md#how-it-was-verified).
- [Formal recurrence](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FormalHecke_Eigensystem.lean#L10-L12) and [weight-one realization](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_LanglandsTunnell_WeightOneRealizationCarriers.lean#L15-L17).
