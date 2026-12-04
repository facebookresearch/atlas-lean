# The normalized idempotent Chern-chain coefficients

Use the diagonal normalized chain model $C_n(A)=A\otimes(A/\mathbb C1)^{\otimes n}$. For a matrix idempotent e, write $p_n=\operatorname{Tr}_r(e,\ldots,e)_n$ and $q_n=\operatorname{Tr}_r(I_r,e,\ldots,e)_n$. Define the formal even coefficient family by $\mathrm{Ch}_0(e)=p_0$ and

$$\mathrm{Ch}_{2m}(e)=(-1)^m\frac{(2m)!}{m!}(p_{2m}-\tfrac12q_{2m}), m\ge1.$$

Every component is an algebraic tensor class; pairing this family with finite cochains is finite.

## Construction

Use the existing matrix trace on normalized diagonal chains. The quotient kills noninitial unit entries, so the displayed p and q expressions are well defined. The family is specified coefficientwise rather than asserted to lie in an entire completion.

## Depends on

- [Normalized Hochschild chains](../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/normalized-hochschild-chain-complex.md)
- [Matrix extensions of cyclic cochains](../cyclic-matrix-extension.md)
- [Coefficient Hochschild cochains](../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)
- [The normalized periodic (b,B) cochain model](../fredholm-characters-and-index-pairings/normalized-periodic-cochain-model.md)

## Expansion

- Construct and compare the normalized diagonal-coefficient Hochschild chains, scalar cochains and b,B maps in the actual held models.
- Compare matrix amplification, finite-cochain evaluation and the specific Chern-chain/transgression formulas; retain the generic HH hold and all genuine stable-idempotent inputs.

## Proof depends on

## Sources

- Ezra Getzler and András Szenes, On the Chern character of a theta-summable Fredholm module, Journal of Functional Analysis84(2)(1989),343–357, DOI10.1016/0022-1236(89)90102-x — [source edition](https://sites.northwestern.edu/getzler/files/2019/08/char.pdf), Normalized chains, author pp.1–2; p_n,q_n and Proposition1.1, author pp.3–4.
