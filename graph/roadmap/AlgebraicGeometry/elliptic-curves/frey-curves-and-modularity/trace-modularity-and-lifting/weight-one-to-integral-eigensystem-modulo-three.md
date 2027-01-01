# From a weight-one form to an integral eigensystem modulo three

Let $N>0$ be divisible by $3$. Put $R=\mathbb Z[\sqrt{-2}]$, with reduction $r:R\to\mathbb F_3$ taking $\sqrt{-2}$ to $-1$. For the quadratic character $\chi$ modulo three, put $e_p=0$ at primes dividing $N$ and $e_p=\chi(p)$ at the other primes. Call a sequence $d$ over $R$ or $\mathbb Z$ an eigensystem here if $d_1=1$ and

$$d_{pn}+e_p d_{n/p}=d_p d_n$$

for every prime $p$ and $n\ge0$, taking $d_{n/p}=0$ when $p\nmid n$.

Let $b:\mathbb N\to R$ be such an eigensystem. Assume that for some ring map $\iota:R\to\mathbb C$ the $\iota(b_n)$ are all the width-one Fourier coefficients of a weight-one cusp form on $\Gamma_1(N)$. Assume also that the weight-two cusp forms on $\Gamma_0(N)$ with integer width-one Fourier coefficients span all of $S_2(\Gamma_0(N))$ over $\mathbb C$.

Then there is an eigensystem $a:\mathbb N\to\mathbb Z$ for the same $e_p$ with $a_n\bmod 3=r(b_n)$ for every $n\ge0$. There is a weight-two cusp form on $\Gamma_0(N)$ with integer Fourier coefficients whose width-one expansion is congruent coefficient by coefficient modulo three to

$$\left(\sum_{n\ge0}a_nX^n\right)\left(1+6\sum_{m\ge1}\left(\sum_{d\mid m}\chi(d)\right)X^m\right).$$

## Depends on

- [Width-one Fourier coefficients](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/q-coeff.md)
- [Integral lattice of cusp forms](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/int-lattice.md)
- [Formal Hecke eigensystems](../../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-algebras-and-deformation-rings/formal-hecke-operators-and-reduction-modulo-3-of/is-eigensystem.md)
- [Quadratic character modulo three](../../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-algebras-and-deformation-rings/formal-hecke-operators-and-reduction-modulo-3-of/chi-neg-three.md)
- [Product with the Eisenstein series](../../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-algebras-and-deformation-rings/formal-hecke-operators-and-reduction-modulo-3-of/bridge-product.md)
- [Realization in the integral lattice](../../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-algebras-and-deformation-rings/formal-hecke-operators-and-reduction-modulo-3-of/is-lattice-realized.md)

## Proof depends on

- [The Hecke recurrence of the coefficients implies the transformation law for the given character](../../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-algebras-and-deformation-rings/formal-hecke-operators-and-reduction-modulo-3-of/nebentypus-of-a-cusp-form-from-the-hecke-recurrence.md), for the transformation law of the weight-one form
- [The weight-one Eisenstein series of the quadratic character modulo three is a modular form](../../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-algebras-and-deformation-rings/formal-hecke-operators-and-reduction-modulo-3-of/weight-one-eisenstein-series-for-chi-neg-three.md), for the product of weight two
- [Cusp forms with coefficients in $\mathbb Z[\sqrt{-2}]$ and their reduction modulo three](../../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-algebras-and-deformation-rings/formal-hecke-operators-and-reduction-modulo-3-of/cusp-forms-with-coefficients-in-the-integers-with-root-minus-two.md), for the descent to integer coefficients
- [Eigensystems with prescribed values at the primes, and their reduction](../../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-algebras-and-deformation-rings/formal-hecke-operators-and-reduction-modulo-3-of/eigensystems-with-prescribed-values-at-the-primes.md), for the integer sequence and its reduction at every index
- [Membership in the integral lattice of cusp forms](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/mem-int-lattice-iff.md)

## Sources

- Anthropic, *Fermat's Last Theorem in Lean 4*, [lattice realization](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_CuspForm_exists_isLatticeRealized_of_isWeightOneChiNegThreeRealized_of_three_dvd.lean#L12-L21), [construction of the sequence](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_CuspForm_exists_isLatticeRealized_of_isWeightOneChiNegThreeRealized_of_three_dvd.lean#L717-L768), [verification](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/README.md#how-it-was-verified).
- [Weight-one coefficients](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_LanglandsTunnell_WeightOneRealizationCarriers.lean#L15-L17), [recurrence](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FormalHecke_Eigensystem.lean#L10-L12), [lattice and product](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_CuspForm_IntegralLattice.lean#L11-L30) and [Eisenstein coefficients](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_ModularForm_EisensteinChiNegThree.lean#L7-L17).
