# The finite normalized even periodic pairing

Let $\varphi=(\varphi_0,\varphi_2,\ldots)$ be a finite normalized even (b,B)-cocycle on a unital complex algebra A, and let $e\in M_r(A)$ be an idempotent. Define

$$P_\varphi(e)=\varphi_{0,r}(e)+\sum_{m\ge1}(-1)^m\frac{(2m)!}{m!}\varphi_{2m,r}(e-\tfrac12I_r,e,\ldots,e).$$

The sum is finite because phi has finite support. The degree-zero term uses e, and the positive terms retain e−I_r/2 in their initial slot.

## Construction

Evaluate each normalized cochain on the matrix idempotent tuple and the specified initial correction. This is exactly the coefficientwise pairing with the normalized idempotent Chern chain. The finiteness concerns the cochain; no infinite homological completion is assumed for this definition.

## Depends on

- [The normalized periodic (b,B) cochain model](../fredholm-characters-and-index-pairings/normalized-periodic-cochain-model.md)
- [Matrix extensions of cyclic cochains](../cyclic-matrix-extension.md)
- [Coefficient Hochschild cochains](../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)

## Proof depends on

- [Matrix compatibility of normalized mixed cochains and residues](normalized-matrix-mixed-and-residue-compatibility.md)

## Expansion

- Construct and compare the normalized diagonal-coefficient Hochschild chains, scalar cochains and b,B maps in the actual held models.
- Compare matrix amplification, finite-cochain evaluation and the specific Chern-chain/transgression formulas; retain the generic HH hold and all genuine stable-idempotent inputs.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings6, AMS/CMI, 2006,71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Theorem2.27(b), pp.82–83; exact normalized idempotent formula.
- Ezra Getzler and András Szenes, On the Chern character of a theta-summable Fredholm module, Journal of Functional Analysis84(2)(1989),343–357, DOI10.1016/0022-1236(89)90102-x — [source edition](https://sites.northwestern.edu/getzler/files/2019/08/char.pdf), Section1 Proposition1.1, matched author pp.3–4.
