# The Galois group of an Artin–Schreier polynomial acts by translations

Let $K$ be a [field](../../../Algebra/rings-and-fields/field.md) of prime characteristic $p$, take $a\in K$, and choose a root $\alpha$ of $X^p-X-a$ (that is, $\wp(\alpha)=a$ for the [Artin–Schreier map](artin-schreier-map.md) $\wp(x)=x^p-x$) in an extension field. Set $L=K(\alpha)$, the [subfield generated](../../extensions-and-closure/generated-subfield.md) by $\alpha$. Then $L/K$ is [Galois](../galois-extension-characterization.md), and the function

$$
\operatorname{Gal}(L/K)\longrightarrow (\mathbb F_p,+),\qquad \sigma\longmapsto \sigma(\alpha)-\alpha
$$

is an injective [group homomorphism](../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md). Its domain is [cyclic](../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md) of order dividing $p$. The statement includes the case $\alpha\in K$, when the group is trivial.

## Sources

- The Stacks Project, *Fields*, [§9.25, opening paragraph before Lemma 9.25.1 (Tag 09I7)](https://stacks.math.columbia.edu/tag/09I7), revision 58aa52616ac4dd2abbe09658e4f090f126371076.
- K. Conrad, [*Linear Independence of Characters*](https://kconrad.math.uconn.edu/blurbs/galoistheory/linearchar.pdf), proof of Theorem 5.13, pp. 14–15, for the translation action in the nontrivial case.
