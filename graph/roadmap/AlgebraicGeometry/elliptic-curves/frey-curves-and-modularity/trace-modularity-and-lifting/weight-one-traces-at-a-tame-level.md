# Weight-one traces at a level free of prime cubes away from three

Let $G_{\mathbb Q}$ be the absolute Galois group of $\mathbb Q$. Let $\rho:G_{\mathbb Q}\to\mathrm{GL}_2(\mathbb F_3)$ be a continuous surjective homomorphism with determinant the mod-three cyclotomic character. Put $R=\mathbb Z[\sqrt{-2}]$ and fix a group homomorphism $\Psi:\mathrm{GL}_2(\mathbb F_3)\to\mathrm{GL}_2(R)$ whose reduction under $\sqrt{-2}\mapsto-1$ modulo three is the identity. For every prime $q\ne3$ and every valuation subring $A$ of $\overline{\mathbb Q}$ over $q$, suppose that $|\rho(I_A)|$ is coprime to $q$, where $I_A$ is the inertia group.

There exist an integer $N>0$ and a sequence $b:\mathbb N\to R$ with all of the following properties:

- $3\mid N$ and $q^3\nmid N$ for every prime $q\ne3$.
- $b_1=1$. For every prime $p$ and $n\ge0$, $b_{pn}+e_p b_{n/p}=b_p b_n$, interpreting $b_{n/p}$ as zero if $p\nmid n$. Here $e_p=0$ if $p\mid N$ and otherwise $e_p=\chi_{-3}(p)$, the quadratic character modulo three.
- Some ring homomorphism $\iota:R\to\mathbb C$ and weight-one cusp form on $\Gamma_1(N)$ give the full width-one Fourier expansion $\sum_{n\ge0}\iota(b_n)X^n$ of that form.
- For every prime $p\nmid 3N$, every valuation subring over $p$ and every $\sigma\in G_{\mathbb Q}$ preserving it and inducing $x\mapsto x^p$ on its residue field, $b_p=\operatorname{tr}(\Psi(\rho(\sigma)))$ in $R$.

## Depends on

- [Valuation subrings over a prime](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/lies-over-prime.md)
- [Inertia in the absolute Galois group](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/inertia-and-roots-of-unity/inertia-subgroup-in.md)
- [Formal Hecke eigensystems](../../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-algebras-and-deformation-rings/formal-hecke-operators-and-reduction-modulo-3-of/is-eigensystem.md)
- [Quadratic character modulo three](../../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-algebras-and-deformation-rings/formal-hecke-operators-and-reduction-modulo-3-of/chi-neg-three.md)
- [Width-one Fourier coefficients](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/q-coeff.md)

## Proof depends on

- [Weight-one trace realization without level control](weight-one-traces-for-a-lift-of-a-surjective-mod-three-representation.md)

## Expansion

Separate the initial cusp form for the complex lift, the tame conductor theorem for that lift and the recovery of an $R$-valued eigensystem with the stated level bounds. No bound on the power of three in the level is required here.

## Sources

- Anthropic, *Fermat's Last Theorem in Lean 4*, [tame level refinement](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_LanglandsTunnell_exists_isWeightOneChiNegThreeRealized_three_dvd_not_cube_dvd_of_coprime.lean#L57-L74), [initial form](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_LanglandsTunnell_exists_isWeightOneChiNegThreeRealized_eq_trace_lift_cuspForm.lean#L121-L144), [conductor step](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_LanglandsTunnell_exists_isWeightOneChiNegThreeRealized_three_dvd_not_cube_dvd_of_coprime.lean#L377-L389), [verification](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/README.md#how-it-was-verified).
- [Formal recurrence](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FormalHecke_Eigensystem.lean#L10-L12) and [weight-one realization](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_LanglandsTunnell_WeightOneRealizationCarriers.lean#L15-L17).
