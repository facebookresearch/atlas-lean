# A finite symbol family lies in one residue-unit image

For a Dedekind domain $A$, a nonzero ideal $\mathfrak q$, a Mennicke symbol $\sigma$ and finitely many values $\sigma(a_i,b_i)$, there are $0\ne d\in\mathfrak q$, $a\equiv1\pmod{dA}$ and $c\in A$ with $aA+cA=A$ such that all these values lie in the image of $h_{a',d}$ for every $a'=a+tcd$, $t\in A$.

## Proof sketch

Choose $0\ne d\in\mathfrak q$, use the principal-ideal representative lemma, and apply the common-coordinate theorem with ideal $dA$. These elementary equivalences also hold modulo $\mathfrak q$, so the values become $\sigma(a,b_i'd)$. If $a$ is a unit, all values are $1$ and one may take $c=0$. Otherwise every $b_i'$ is nonzero. Take $c=\prod_i b_i'$, which is coprime to $a$. Changing $a$ to $a+tcd$ is a permitted first-coordinate change for every pair, so the values are unchanged. Each $b_i'$ is a unit modulo the new first coordinate, and the values therefore lie in its residue-unit homomorphism image. An empty family is handled by $a=1,c=0$.

## Depends on

- [Mennicke symbol](mennicke-symbol.md)
- [Residue units give a Mennicke homomorphism](residue-unit-mennicke-homomorphism.md)

## Proof depends on

- [A relative pair has a representative modulo a smaller principal ideal](principal-stricter-ideal-pair-representative.md)
- [Mennicke–Newman common first coordinate](mennicke-newman-common-first-coordinate.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33 (1967), 59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), Lemma 2.7(d), complete representative and progression argument, printed p.67.
