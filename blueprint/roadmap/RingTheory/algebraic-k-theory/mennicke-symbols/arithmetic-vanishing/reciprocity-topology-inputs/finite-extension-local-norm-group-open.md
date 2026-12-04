# A finite-extension local norm group is open

Let $K$ be a characteristic-zero non-archimedean local field in the valuative model and $L/K$ a finite field extension. The norm group $\operatorname{Nm}_{L/K}(L^\times)$ is open in $K^\times$. No abelian or Galois hypothesis on $L/K$ is required.

## Proof sketch

Put $d=[L:K]\ge1$. The norm of a base scalar $x\in K^\times$ is $x^d$, so every $d$-th power in $K^\times$ belongs to the norm group. With the canonical compatible additive uniformity, the native local-field instances make the valuation ring $A$ a characteristic-zero DVR complete for its maximal-ideal-adic topology. The deep integer-power theorem gives $U_s^d=U_t$ for positive levels. Thus the norm group contains the open subgroup given by the image of $U_t$ in $K^\times$. It is a union of cosets of this open subgroup and hence is open.

## Depends on

- [Non-archimedean local fields in the valuative model](valuative-nonarchimedean-local-field.md)

## Proof depends on

- [The norm of a base scalar is its rank power](finite-basis-scalar-norm.md)
- [Positive integer powers have a deep principal-unit image](deep-positive-integer-principal-unit-image.md)
- [Principal-unit neighborhoods are open in the field units](principal-unit-neighborhoods-open-in-field-units.md)

## Sources

- Mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LocalField/Basic.lean#L176), DVR and IsAdicComplete integer-ring instances; the canonical compatible uniformity is explicitly used; exact declaration, hypotheses and proof read.
- Mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Norm/Defs.lean#L86), Algebra.norm_algebraMap_of_basis; exact declaration, hypotheses and proof read.
