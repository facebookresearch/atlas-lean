# Integral Fourier expansions span the weight-two cusp forms

For every integer $N>0$, let $S=S_2(\Gamma_0(N))$ be the complex vector space of weight-two cusp forms on $\Gamma_0(N)$. Write $c_n(f)$ for the coefficient of index $n$ in the width-one Fourier expansion of $f$ at infinity. Define

$$L=\operatorname{span}_{\mathbb Z}\{f\in S:\ c_n(f)\in\mathbb Z\text{ for every }n\ge0\}.$$

Then $\operatorname{span}_{\mathbb C} L=S$. Equivalently, the forms with integer coefficients themselves span $S$ over $\mathbb C$. This includes the case $S=0$.

## Depends on

- [Width-one Fourier coefficients](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/q-coeff.md)
- [Integral lattice of cusp forms](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/int-lattice.md)

## Proof depends on

- [Coefficients of the Hecke operator at a good prime](../../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-operators-on-q-expansions/hecke-operator/q-coeff-hecke-t.md)
- [Coefficients of the Hecke operator at a level prime](../../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-operators-on-q-expansions/hecke-operator/q-coeff-hecke-u.md)
- [Vanishing constant coefficient](../../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-operators-on-q-expansions/existence-of-normalized-eigenforms-of-weight-two/q-coeff-zero.md)

## Expansion

Separate finiteness of the integral Hecke algebra in weight two from the dimension of its complex span. Recover cusp forms from the coordinate functionals of a basis using the first Fourier coefficient. Check integrality of all coefficients and the spanning argument separately.

## Sources

- Anthropic, *Fermat's Last Theorem in Lean 4*, [integral structure in weight two](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_CuspForm_hasIntegralStructure_two.lean#L19), [definition](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_CuspForm_IntegralStructure.lean#L3-L8), [Hecke algebra argument](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_CuspForm_hasIntegralStructure_two.lean#L103-L212), [verification](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/README.md#how-it-was-verified).
- [Equivalence with the spanning condition](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_CuspForm_hasIntegralBasis_iff_hasIntegralStructure_two.lean#L7) for [forms with integral coefficients](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_CuspForm_IntegralLattice.lean#L11-L18).
