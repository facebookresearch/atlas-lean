# Three-species lower bound for ACR and nondegenerate multistationarity in at-most-bimolecular networks

An at-most-bimolecular mass-action system that has both absolute concentration robustness and two nondegenerate positive steady states in one compatibility class needs at least three species, three reactant complexes, five complexes and a two-dimensional stoichiometric subspace; without conservation laws it needs more.

**Setting.** Let $G$ be a [chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md) with species $X_1, \dots, X_n$ and reactions $y_j \to y_j'$ ($j = 1, \dots, r$), complexes in $\mathbb{Z}^n_{\ge 0}$. The network is *at-most-bimolecular* if every complex has molecularity (sum of its coefficients) at most two. Its [stoichiometric subspace](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md) $S$ is spanned by the reaction vectors $y_j' - y_j$; the *dimension* of $G$ is $\dim S$, and $G$ is *full-dimensional* if $S = \mathbb{R}^n$, that is, if $G$ has no linear conservation law. For positive rate constants $\kappa \in \mathbb{R}^r_{>0}$ let $f_\kappa$ be the [mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md); the stoichiometric compatibility class of $x_0$ is $(x_0 + S) \cap \mathbb{R}^n_{\ge 0}$. A positive steady state $x^*$ is *nondegenerate* if the Jacobian $df_\kappa(x^*)$ maps $S$ onto $S$. The system $(G, \kappa)$ is *nondegenerately multistationary* if some stoichiometric compatibility class contains more than one nondegenerate positive steady state, and it has *absolute concentration robustness* (ACR) in $X_i$ if it has a positive steady state and all its positive steady states have the same $i$-th coordinate.

**Statement.** Suppose $G$ is at-most-bimolecular and, for some $\kappa^* \in \mathbb{R}^r_{>0}$, the system $(G, \kappa^*)$ has ACR in some species and is nondegenerately multistationary. Then

1. $n \ge 3$;
2. $G$ has at least three distinct reactant complexes, hence at least three reactions, and at least five distinct complexes;
3. $\dim S \ge 2$.

If moreover $G$ is full-dimensional, then

4. $G$ has at least $n + 2$ distinct reactant complexes, hence at least $n + 2$ reactions;
5. $\dim S \ge 3$.

## Depends on

- [Chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)
- [Complexes of a chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/complexes.md)
- [Stoichiometric subspace](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md)
- [Stoichiometric compatibility class](../../chemical-reaction-network-theory/persistence-of-mass-action-systems/stoichiometric-compatibility-class.md)
- [Mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)
- [Static absolute concentration robustness](static-and-dynamic-absolute-concentration-robustness.md)

## Proof depends on

- [Mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)
- [Analyticity of the mass-action field](../mass-action-systems/mass-action/mass-action-field-cont-diff.md)
- [Values in the stoichiometric subspace](../mass-action-systems/mass-action/mass-action-field-mem.md)
- [Boundary sign of mass-action kinetics](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/invariant-regions/mass-action-field-nonneg-of-eq-zero.md)
- [Monomolecular networks are not nondegenerately multistationary](../../chemical-reaction-network-theory/monomolecular-networks-are-not-nondegenerately-multistationary.md)
- [Mass action as a linear map on monomials](../disguised-toric-locus/toric-steady-states/mass-action-field-eq-sigma-map.md)
- [Horn–Jackson: one equilibrium per compatibility class](../complex-balancing-and-the-deficiency-zero-theore/exists-unique-equilibrium-of-is-complex.md)
- [Deficiency-one theorem, uniqueness](../../network-control-and-stability/multistationarity-and-uniqueness-of-equilibria/deficiency-one-theorem/eq-of-pos-steady-state.md)

## Remarks

The source's claims beyond the statement above.

*Proof in the source.* Part 3 is Lemma 3.20 of the source; parts 1, 2 and 5 are its Theorem 4.1, proved in its Section 4; part 4 is its Theorem 5.1, proved in its Section 5. The bounds are attained by an explicit two-dimensional network with three species, three reactant complexes and five complexes (Example 4.10 of the source).

*Related.* The definitions of nondegenerate steady state ($df_\kappa(x^*)$ maps $S$ onto $S$) and of nondegenerate multistationarity are those used in [monomolecular networks are not nondegenerately multistationary](../../../systems-biology/chemical-reaction-network-theory/monomolecular-networks-are-not-nondegenerately-multistationary.md). The ACR definition here also requires a positive steady state, as in Definition 2.7(1); Remark 2.8 discusses conventions that omit this existence requirement. See also [absolute concentration robustness](../../../systems-biology/reaction-network-structure/absolute-concentration-robustness/README.md).

## Sources

- N. Kaihnsa, T. Nguyen and A. Shiu, *Absolute concentration robustness and multistationarity in reaction networks: conditions for coexistence*, European Journal of Applied Mathematics 35 (2024) 566–600, <https://doi.org/10.1017/S0956792523000335>; published version, Section 2 (stoichiometric subspace and dimension, nondegenerate steady states, multistationarity, Definition 2.7 of ACR), Theorem 1.2 with the pointers to Lemma 3.20, Theorem 4.1 and Theorem 5.1, the definition of at-most-bimolecular networks in Section 2.1 ("every complex $y_i$ satisfies $y_{i1} + \dots + y_{in} \le 2$"), and Example 4.10.
