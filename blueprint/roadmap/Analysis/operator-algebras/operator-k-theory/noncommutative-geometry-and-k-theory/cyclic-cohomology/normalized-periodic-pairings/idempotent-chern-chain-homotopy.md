# The coefficientwise idempotent Chern-chain transgression

Let $e_t\in M_r(A)$ be a C1 idempotent family on [0,1] whose entries and derivatives lie in a fixed finite-dimensional complex subspace of A. Put $a_t=\dot e_t(2e_t-I_r)$ and form the insertion in the matrix algebra before taking its chain trace:

$$T(e_t,\dot e_t)=\operatorname{Tr}_{r,*}\bigl(I_{a_t}^{M_r(A)}\mathrm{Ch}^{M_r(A)}(e_t)\bigr).$$

Then $\partial_t\mathrm{Ch}^{A}(e_t)=(b+B)T(e_t,\dot e_t)$ coefficientwise, where $\mathrm{Ch}^{A}(e_t)=\operatorname{Tr}_{r,*}\mathrm{Ch}^{M_r(A)}(e_t)$. Each component is an algebraic finite tensor expression; no topology on all of A is required.

## Proof sketch

Differentiate e²=e in the matrix algebra to obtain e e′+e′ e=e′ and e e′ e=0, hence e′=[a_t,e]. Apply the Cartan identity to the closed Chern chain over M_r(A); its derivative is the matrix Lie derivative. Only then apply the normalized matrix chain trace, which commutes with b and B. Each fixed component and its scalar evaluation is differentiable because all coefficients lie in finite-dimensional spans of products of the specified entries. The insertion is not applied to an A-chain with a matrix-valued parameter.

## Depends on

- [The normalized idempotent Chern-chain coefficients](normalized-idempotent-chern-chain.md)
- [Coefficient Hochschild cochains](../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)
- [The normalized periodic (b,B) cochain model](../fredholm-characters-and-index-pairings/normalized-periodic-cochain-model.md)

## Proof depends on

- [The normalized idempotent chain is a mixed cycle](normalized-idempotent-chern-chain-cycle.md)
- [The inner Cartan identity in the adopted chain convention](normalized-chain-inner-cartan-identity.md)
- [Matrix compatibility of normalized mixed cochains and residues](normalized-matrix-mixed-and-residue-compatibility.md)

## Expansion

- Construct and compare the normalized diagonal-coefficient Hochschild chains, scalar cochains and b,B maps in the actual held models.
- Compare matrix amplification, finite-cochain evaluation and the specific Chern-chain/transgression formulas; retain the generic HH hold and all genuine stable-idempotent inputs.
- Construct the matrix-algebra insertion and apply the normalized chain trace afterwards, with its explicit b,B compatibility; a matrix parameter is not an element of A.

## Sources

- Ezra Getzler and András Szenes, On the Chern character of a theta-summable Fredholm module, Journal of Functional Analysis84(2)(1989),343–357, DOI10.1016/0022-1236(89)90102-x — [source edition](https://sites.northwestern.edu/getzler/files/2019/08/char.pdf), Proposition1.3 and its proof from Lemma1.2, author p.5; the contraction sign is fixed as in the preceding lemma.
