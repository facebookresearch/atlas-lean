# A semilocal unimodular pair can be shifted to a unit

Let $A$ be a semilocal commutative ring and suppose $(a,b)\in W_A(A)$. Then some $t\in A$ makes $a+tb$ a unit of $A$.

## Proof sketch

At each maximal ideal choose residue $t=0$ when $a$ is nonzero in the residue field and residue $t=1$ otherwise; in the latter case $b$ is nonzero. The distinct-maximal-ideal comaximality theorem and the Chinese remainder isomorphism lift these finitely many choices to one $t\in A$. The element $a+tb$ belongs to no maximal ideal. The native nonunit-maximal-ideal theorem then implies that it is a unit.

## Depends on

- [Semilocal commutative ring](semilocal-ring.md)
- [Relative unimodular pairs](../../../algebraic-k-theory/mennicke-symbols/relative-unimodular-pairs.md)

## Proof depends on

- [Chinese remainder theorem as an algebra isomorphism](../../../ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/quotient-inf-alg-equiv-pi-quotient.md)
- [Distinct maximal ideals are comaximal](../../../commutative-rings/maximal-ideals-and-quotients/distinct-maximal-ideals-are-comaximal.md)
- [A nonunit belongs to a maximal ideal](../../../commutative-rings/maximal-ideals-and-quotients/nonunit-is-contained-in-a-maximal-ideal.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33 (1967), 59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), §2, semilocal reduction immediately before Lemma 2.2, printed p.66.
