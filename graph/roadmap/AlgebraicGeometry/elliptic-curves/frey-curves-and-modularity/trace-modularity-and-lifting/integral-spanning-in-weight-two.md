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
- [Hecke endomorphisms of $J_0(N)$](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-endomorphisms-of-the-modular-jacobian.md)
- [Finite generation of homomorphism groups of abelian varieties](../../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/homomorphisms-and-tate-modules/finite-generation-of-homomorphism-groups.md)
- [Torsion-freeness of homomorphism groups of abelian varieties](../../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/homomorphisms-and-tate-modules/homomorphisms-of-abelian-varieties-and-tate-modules.md)
- [Freeness of finitely generated torsion-free modules over a principal ideal domain](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/finite-torsion-free-module-pid-free.md)
- [Finite bases for submodules of finite free modules over a principal ideal domain](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/smith-normal-form/submodules-of-finite-free-modules-over-a-pid.md)
- [The action of Hecke endomorphisms on weight-two cusp forms](../../../algebraic-curves/shimura-construction-of-the-abelian-variety/hecke-operators-and-hecke-endomorphisms-under-mu.md)
- [Weight-two cusp forms as a free module of rank one over the complex Hecke algebra](../../../algebraic-curves/shimura-construction-of-the-abelian-variety/cusp-forms-free-of-rank-one-over-the-hecke-algebra.md)
- [The perfect pairing by the first Fourier coefficient](../../../../NumberTheory/modular-forms-q-series/hecke-operators/hecke-algebra-pairing-with-weight-two-cusp-forms.md)
- [Membership in the integral lattice of cusp forms](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/mem-int-lattice-iff.md)

## Sources

- Anthropic, *Fermat's Last Theorem in Lean 4*, [integral structure in weight two](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_CuspForm_hasIntegralStructure_two.lean#L19), [definition](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_CuspForm_IntegralStructure.lean#L3-L8), [Hecke algebra argument](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_CuspForm_hasIntegralStructure_two.lean#L103-L212), [verification](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/README.md#how-it-was-verified).
- [Equivalence with the spanning condition](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_CuspForm_hasIntegralBasis_iff_hasIntegralStructure_two.lean#L7) for [forms with integral coefficients](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_CuspForm_IntegralLattice.lean#L11-L18).
