# Elementary transitivity on Dedekind unimodular vectors

For a Dedekind domain $A$ and $n\ge3$, let $v=(v_1,\ldots,v_n)\in A^n$ satisfy $\sum_{i=1}^n v_iA=A$. Then some $e\in E_n(A)$ carries the column $v$ to the last standard basis vector.

## Proof sketch

Shorten the coordinates and use a linear combination of the shortened coordinates to remove the last coordinate by elementary operations. Repeat until two coordinates remain. If these are $a,b$ with $ax+by=1$, use the last spare zero coordinate to form $1$ from $x$ times the first coordinate and $y$ times the second; use that unit coordinate to remove $a,b$. All these operations act on the ordinary unimodular column; no proper-ideal relative-pair orbit is asserted.

## Depends on

- [Finite elementary matrix subgroup](../../../../GroupTheory/linear-groups/general-linear-groups/matrix-group-foundations/finite-elementary-matrix-subgroup.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)

## Proof depends on

- [Unimodular row shortening over a Dedekind domain](dedekind-unimodular-row-shortening.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33 (1967), 59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), Theorem 7.5(a), unit-ideal case, printed p.106; explicit shortening and spare-coordinate route.
