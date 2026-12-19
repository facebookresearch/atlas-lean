# Culik-Harju and Pixton theorem: finite splicing systems generate only regular languages

Splicing systems, which model restriction enzymes cutting and ligase rejoining DNA strings, produce only regular languages when the initial language is regular and the set of splicing rules is finite.

Let $A$ be a finite alphabet. A splicing rule is a quadruple $r=(u_1,u_2;u_3,u_4)$ of words, acting on $x=x_1u_1u_2x_2$ and $y=y_1u_3u_4y_2$ to produce $x_1u_1u_4y_2$. For a language $L\subseteq A^*$ and a set $R$ of rules, let $\sigma_R(L)$ be the set of all words so produced from pairs in $L$, and let $\sigma_R^*(L)$ be the smallest language containing $L$ and closed under $\sigma_R$.

**Theorem (Pixton, 1996).** Under the hypotheses above, if $L$ is regular and $R$ is finite then $\sigma_R^*(L)$ is regular:

$$
L\ \text{regular},\ |R|<\infty\ \implies\ \sigma_R^{*}(L)\ \text{regular}.
$$

Finiteness of $R$ is essential: with a regular infinite set of rules, iterated splicing generates non-regular languages.

## Depends on

None.

## Proof depends on

- [Homomorphic images of regular languages over finite alphabets are regular](../../../../TheoryOfComputation/regular-languages/automata-and-expressions/closure-properties-of-regular-languages/hom-image.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Head splicing systems and their iterated closure.
2. Finite-automaton gadgets recognizing splice sites.
3. Construction of a finite automaton for $\sigma_R^*(L)$ by adding transitions for each rule, with closure under homomorphic images and intersections.
4. Proof of regularity and examples where infinite rule sets fail.

## Sources

- [D. Pixton, *Regularity of splicing languages*, Discrete Applied Mathematics 69(1-2) (1996), 101-124.](https://doi.org/10.1016/0166-218X(95)00079-7)
- [T. Head, *Formal language theory and DNA: an analysis of the generative capacity of specific recombinant behaviors*, Bulletin of Mathematical Biology 49(6) (1987), 737-759.](https://doi.org/10.1007/BF02481771)
