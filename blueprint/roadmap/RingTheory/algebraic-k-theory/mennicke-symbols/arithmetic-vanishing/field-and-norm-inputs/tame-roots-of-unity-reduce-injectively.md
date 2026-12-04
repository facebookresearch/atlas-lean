# Prime-to-residue-characteristic roots of unity reduce injectively

Let $A$ be a discrete valuation ring with fraction field $K$ and residue characteristic $p$. If $m\ge1$ and $p\nmid m$, reduction embeds $\mu_m(K)$ into the units of the residue field.

## Proof sketch

An $m$-th root of unity has valuation zero, so it is an integral unit. If two roots have the same reduction, their ratio $\zeta$ reduces to1. If $\zeta\ne1$, the geometric-series identity gives $1+\zeta+\cdots+\zeta^{m-1}=0$. Reduction would give $m=0$, contradicting $p\nmid m$. Thus the roots coincide.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33 (1967),59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), Power residue symbol definition preceding(A.16), printed p.86; the injectivity proof is explicit.
