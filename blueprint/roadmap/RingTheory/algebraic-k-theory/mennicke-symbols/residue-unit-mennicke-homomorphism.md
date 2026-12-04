# Residue units give a Mennicke homomorphism

Let $A$ be a Dedekind domain, $\mathfrak q\ne0$, and $\sigma:W_{\mathfrak q}(A)\to C$ a Mennicke symbol. If $d\in\mathfrak q$ and $a\equiv1\pmod{dA}$, then $h_{a,d}:(A/aA)^\times\to C$, $\bar b\mapsto\sigma(a,bd)$, is a well-defined homomorphism and is trivial on the image of $A^\times$.

## Proof sketch

Changing $b$ by a multiple of $a$ gives an allowed second-coordinate change after multiplication by $d\in\mathfrak q$. Since $a\equiv1\pmod{dA}$, the element $d$ is a unit modulo $aA$, so all the displayed pairs are unimodular. The unit-residue lemma gives $\sigma(a,d)=1$. Applying MS2 to $(a,b_1d)$ and $(a,b_2d)$ gives $\sigma(a,b_1b_2d^2)$; applying it to $(a,b_1b_2d)$ and $(a,d)$ shows this equals $\sigma(a,b_1b_2d)$. Thus the map is multiplicative. If $b$ is a unit of $A$, then $bdA=dA$, so $a\equiv1\pmod{bdA}$ and the value is $1$.

## Depends on

- [Mennicke symbol](mennicke-symbol.md)

## Proof depends on

- [A unit residue makes a Mennicke symbol trivial](mennicke-symbol-unit-residue-vanishing.md)
- [Multiplication of second coordinates preserves relative unimodularity](relative-unimodular-pair-product.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33 (1967), 59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), Lemma 2.7(c), map (2.8), and Lemma 2.9(a), printed pp.67–68.
