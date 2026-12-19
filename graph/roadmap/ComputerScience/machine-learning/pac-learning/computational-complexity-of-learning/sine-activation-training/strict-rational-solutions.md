# Strict existential real arithmetic has enumerable rational solutions

Let $\varphi(x_1,\ldots,x_n)$ be an existential formula over the reals using effectively continuous functions, with only strict inequality atoms, conjunction, disjunction and existential quantification. The functions are given by codes for their rational interval enclosures. Then the set

$$
\{a\in\mathbb Q^n : \mathbb R_{\mathrm{ECF}}\models\varphi(a)\}
$$

is recursively enumerable. The free variables take the indicated rational values; existentially bound variables still range over all reals. In particular, $\exists\mathbb R^{<}_{\mathrm{ECF}}\subseteq\Sigma^0_1$, where $\mathrm{ECF}$ denotes the effectively continuous functions.

## Depends on

- [Effective continuity by rational interval enclosures](effective-continuity.md)
- [Existential real arithmetic with additional functions](extended-existential-real-arithmetic.md)
- [The arithmetical class $\Sigma_n$](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

The full proof uses effective closure under composition, semidecidability of strict tests at rational inputs, and the existence of rational witnesses in nonempty open solution sets (Lemmas 2, 4, 6 and 7 of the full version).

- [The identification of $\Sigma^0_1$ with recursive enumerability](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [Closure under computable precomposition](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/comp-closure.md)

## Sources

- T. Hankala, M. Hannula, J. Kontinen and J. Virtema, [Complexity of Neural Network Training and ETR: Extensions with Effectively Continuous Functions](https://ojs.aaai.org/index.php/AAAI/article/download/29118/30114), AAAI 2024, p. 12280, Theorem 4; its full proof, including openness and rational witnesses, is in [arXiv:2305.11833v1](https://arxiv.org/abs/2305.11833v1), Lemmas 4, 6–7 and Theorem 8.
