# The penalty bound when a counted relation gains a fact

For a database $D$, suppose that each relation $P$ counted by $\zeta_b$ has at least as many facts as in $D_{\mathrm{Arena}}$, and that at least one of those relations has strictly more. Under these hypotheses, labelled (a) and (b) in the proof of Lemma 18, $\zeta_b(D)\ge A\,\zeta_b(D_{\mathrm{Arena}})=c$.

## Proof sketch

The penalty is the product of the counts from the individual relation symbols. None of its factors decreases. For a relation that gains a fact, the chosen exponent makes the ratio of the new factor to the old one at least $A$.

## Depends on

- [The relation-count penalty query](fact-penalty.md)

## Proof depends on

- [Disjoint conjunction multiplies Boolean query counts](disjoint-query-product.md)

## Sources

- Jerzy Marcinkowski and Mateusz Orda, [“Bag Semantics Conjunctive Query Containment. Four Small Steps Towards Undecidability”](https://doi.org/10.1145/3651604), *Proceedings of the ACM on Management of Data* 2(2), article 103 (PODS 2024). Locators refer to [arXiv:2503.18003v1](https://arxiv.org/abs/2503.18003v1), §4.5, equation $(*)$, hypotheses (a)–(b) and final inequality in the proof of Lemma 18.
