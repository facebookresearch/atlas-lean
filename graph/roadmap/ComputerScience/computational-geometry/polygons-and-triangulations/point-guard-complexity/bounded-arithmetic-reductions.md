# The arithmetic reductions from ETR to ETR-INV

How does one replace an existential formula over the reals by equations on the fixed interval $[1/2,2]$? The arithmetic part of the reduction has four stages. It first encodes the formula by constant, addition and multiplication equations over unrestricted reals; it then bounds the variables, shifts the bounded computation to $[1/2,2]$, and eliminates general multiplication in favor of addition and inversion.

A breakdown of this construction should separate the polynomial encoding of a quantifier-free formula, the bound ensuring that a nonempty solution set has a sufficiently small witness, and the bounded arithmetic substitutions. For each substitution it should track the range of the auxiliary variables, preservation of satisfiability in both directions, and the size of the output. To recover coordinates rather than just a yes/no answer, it should also track the rational changes of scale and origin on the original variables.

## Depends on

- [The existential theory of the reals as a decision problem](existential-theory-of-the-reals.md)
- [ETR-INV: addition and inversion on a bounded interval](etr-inv.md)

## Proof depends on

None.

## Sources

- M. Abrahamsen, A. Adamaszek and T. Miltzow, “The Art Gallery Problem is $\exists\mathbb{R}$-complete,” *Journal of the ACM* 69(1), Article 4, §4, Definition 15, proof of Theorem 16, Lemma 17, Corollary 18 and Lemma 19. [Published article](https://doi.org/10.1145/3486220); [arXiv:1704.06969v4](https://arxiv.org/abs/1704.06969v4), §3, Definition 6, proof of Theorem 7, Lemma 8, Corollary 9 and Lemma 10.
