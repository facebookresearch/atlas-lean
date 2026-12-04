# Localization commutes with ideal quotients

Let $B$ be a commutative-ring localization of $R$ at $S$, let $J$ be an ideal of $B$, and put $I=J\cap R$. Then $B/J$ is a localization of $R/I$ at the image of $S$.

## Proof sketch

The induced quotient map sends the images of $S$ to units, and every quotient element is represented by a fraction. For the equality condition, if $\iota(a-a')\in J=IB$, the extended-ideal membership theorem gives $i\in I,s\in S$ with $\iota(s(a-a'))=\iota(i)$. The localization equality condition then gives $t\in S$ with $ts(a-a')=ti\in I$. These are precisely the three localization conditions over $R/I$. The proof includes $J=B$, where both quotients are zero rings.

## Depends on

- [Localization property of a commutative algebra](localization-property.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/quotient-ring.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)

## Proof depends on

- [Every localized ideal is extended from its contraction](localized-ideal-extension-contraction.md)
- [Fraction witnesses for membership in an extended ideal](membership-in-an-extended-localized-ideal.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33 (1967), 59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), Lemma2.1, printed p.65, uses localization of nonzero quotients; the general quotient compatibility is the explicit three-condition derivation from the implemented ideal-localization inputs.
