# Polynomial inputs to the bag-containment reduction

An input consists of a natural number $A\ge 2$ and two polynomials in numerical variables $x_1,\ldots,x_n$. They are presented on the same list of monomials:

$$
P_s=\sum_{i=1}^m c_{s,i}T_i,\qquad P_b=\sum_{i=1}^m c_{b,i}T_i.
$$

Each $T_i$ is written as a product of exactly $d$ variables, with the same $d$ for every $i$ and with $x_1$ first in every product. Variables may repeat. The coefficients are natural numbers with $1\le c_{s,i}\le c_{b,i}$ for each $i$. A valuation $\Xi$ assigns a natural number to every numerical variable.

## Depends on

- [Inputs of Hilbert's tenth problem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/h10-input.md)

## Proof depends on

## Sources

- Jerzy Marcinkowski and Mateusz Orda, [“Bag Semantics Conjunctive Query Containment. Four Small Steps Towards Undecidability”](https://doi.org/10.1145/3651604), *Proceedings of the ACM on Management of Data* 2(2), article 103 (PODS 2024). Locators refer to [arXiv:2503.18003v1](https://arxiv.org/abs/2503.18003v1), §4.1, Lemma 11 (input conditions), and §4.4, footnote 10.
