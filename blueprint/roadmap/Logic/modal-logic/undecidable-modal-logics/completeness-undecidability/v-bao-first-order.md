# Complete additivity of modal operators is first-order definable

For a fixed finite modal signature, the class of $\mathcal V$-BAOs is first-order definable in the language of Boolean algebras with the named unary operators. More explicitly, within BAOs, each $\Diamond_i$ is completely additive if and only if the following sentence holds (with $x\le y$ written as $x\wedge y=x$ in the algebraic language):

$$
\forall a\,\forall b\,\bigl(a\wedge\Diamond_i b\ne\bot\;\Longrightarrow\;
\exists c\,(c\ne\bot\land c\le b\land
\forall d\,((d\ne\bot\land d\le c)\Longrightarrow a\wedge\Diamond_i d\ne\bot))\bigr).
$$

## Depends on

- [Completely additive Boolean algebra with operators](completely-additive-bao.md)

## Proof depends on

None.

## Expansion

Link the join-infinite distributive law in a Boolean algebra, for joins that exist. It is used for one direction of the equivalence. The other direction constructs a subset with join $b$ whose image does not have $\Diamond_i b$ as its join.

## Sources

- W. H. Holliday and T. Litak, "Complete Additivity and Modal Incompleteness", *The Review of Symbolic Logic* 12(3), 487–535 (2019), <https://doi.org/10.1017/S1755020317000259>. Locators are to the authors’ copy dated June 15, 2019, <https://arxiv.org/abs/1809.07542v2>, §4, pp. 15–17 (condition (R), Theorems 4.2–4.3 and Corollary 4.5); Remark 3.4, p. 13, gives the operator-by-operator polymodal convention.
