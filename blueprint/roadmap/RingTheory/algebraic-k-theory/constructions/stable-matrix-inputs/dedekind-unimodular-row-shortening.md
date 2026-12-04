# Unimodular row shortening over a Dedekind domain

Let $A$ be a Dedekind domain, $m\ge3$, and $\sum_{i=1}^m a_iA=A$. There are $t_1,\ldots,t_{m-1}\in A$ such that the coordinates $a_i+t_i a_m$, $i<m$, generate the unit ideal.

## Proof sketch

If $a_m=0$, no changes are needed. If $a_{m-1}=0$, put $a_m$ in that coordinate. Otherwise reduce modulo the nonzero element $a_{m-1}$; this quotient is semilocal. At each maximal ideal choose the coefficient of $a_m$ in the first coordinate to be 1 if all preceding coordinates vanish there, and 0 otherwise. The Chinese remainder theorem supplies one coefficient with these residues. Thus the shortened coordinates generate the unit ideal modulo $a_{m-1}$ and hence in A.

## Depends on

- [Relative unimodular pairs](../../mennicke-symbols/relative-unimodular-pairs.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)

## Proof depends on

- [A nonzero principal quotient of a Dedekind domain is semilocal](../../../dedekind-domains/characterizations-of-dedekind-domains/nonzero-principal-quotient-is-semilocal.md)
- [Chinese remainder theorem as an algebra isomorphism](../../../ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/quotient-inf-alg-equiv-pi-quotient.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33 (1967), 59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), Condition (7.2)_3 and Theorem 7.4 specialized to Dedekind domains, printed p.106, with the semilocal proof route expanded here.
