# Existential sine arithmetic lies in the third arithmetical level

Let $E_{\sin}$ be the set of encodings of true existential sentences over $(\mathbb R,+,\times,<,=,0,1,\sin)$, allowing equality and strict inequality atoms and using conjunction and disjunction. Ill-formed encodings are not in the set.

**Theorem.** The decision problem $E_{\sin}$ belongs to $\Sigma^0_3$.

## Proof

Convert a sentence to a flat system with $n$ real variables. For a point $x\in\mathbb R^n$, let $P(x)$ be the sum of the squares of the differences between the two sides of its constraints, with the empty sum taken as zero. Then the sentence is true exactly when $P$ has a real zero. The function $P$ is continuous and admits effective real-value approximations at rational tuples, uniformly from the finite system, by effective continuity of sine and closure under composition.

A real zero exists if and only if

$$
\exists B\in\mathbb N_{>0}\;\forall k\in\mathbb N_{>0}\;\exists q\in\mathbb Q^n\quad
\bigl(\|q\|_\infty<B\land |P(q)|<2^{-k}\bigr),
$$

where $\mathbb N_{>0}$ is the set of positive integers and $\|q\|_\infty=\max(\{0\}\cup\{|q_i|:1\le i\le n\})$. For the forward implication, choose $B$ strictly larger than the norm of a zero and use continuity and density of rational tuples. For the reverse implication, choose one approximating tuple for each $k$. All the tuples lie in the same bounded cube, whose closure is compact. A convergent subsequence has a limit in that closure, and continuity makes the limit a zero. The single bound $B$, chosen before $k$, is what makes the compactness argument apply.

The strict test at a given rational tuple is semidecidable: check the norm bound by rational arithmetic and compute successively tighter enclosures of $P(q)$ until one lies inside $(-2^{-k},2^{-k})$. The rational tuple and a finite accepting computation can be encoded together as a single natural-number witness in the final existential block. The resulting quantifier pattern over a computable predicate is $\exists\forall\exists$, giving the claimed upper bound.

## Depends on

- [The arithmetical class $\Sigma_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [Flat sine constraints capture existential sine arithmetic](flat-sine-constraints.md)

## Sources

- Teemu Hankala, Miika Hannula, Juha Kontinen and Jonni Virtema, “Complexity of Neural Network Training and ETR: Extensions with Effectively Continuous Functions,” AAAI 2024, <https://doi.org/10.1609/aaai.v38i11.29118>. Section III, Definition 1 and Lemmas 2–4 (pp. 3–4), Theorem 11 and display (2) (p. 6), and Theorem 13 (p. 7) in the [2023 arXiv version](https://arxiv.org/pdf/2305.11833v1). The proof uses their bounded approximation argument, with the flat normal form of Lemma 22 (pp. 9–10) to obtain the zero equation.
