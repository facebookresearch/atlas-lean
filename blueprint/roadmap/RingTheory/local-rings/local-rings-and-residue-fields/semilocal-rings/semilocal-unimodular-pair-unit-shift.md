# A semilocal unimodular pair can be shifted to a unit

Let $A$ be a semilocal commutative ring and suppose $(a,b)\in W_A(A)$. Then some $t\in A$ makes $a+tb$ a unit of $A$.

## Proof sketch

At each maximal ideal choose residue $t=0$ when $a$ is nonzero in the residue field and residue $t=1$ otherwise; in the latter case $b$ is nonzero. Distinct maximal ideals are comaximal, so the Chinese remainder isomorphism lifts these finitely many choices to one $t\in A$. The element $a+tb$ lies in no maximal ideal. A nonunit generates a proper ideal; a chain of proper ideals has a proper union, so Zorn’s lemma extends it to a maximal ideal. Hence $a+tb$ is a unit.

## Depends on

- [Semilocal commutative ring](semilocal-ring.md)
- [Relative unimodular pairs](../../../algebraic-k-theory/mennicke-symbols/relative-unimodular-pairs.md)

## Proof depends on

- [Chinese remainder theorem as an algebra isomorphism](../../../ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/quotient-inf-alg-equiv-pi-quotient.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33 (1967), 59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), §2, semilocal reduction immediately before Lemma 2.2, printed p.66.
