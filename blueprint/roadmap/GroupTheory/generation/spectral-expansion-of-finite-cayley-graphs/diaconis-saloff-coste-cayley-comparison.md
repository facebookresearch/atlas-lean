# Diaconis–Saloff-Coste spectral comparison between generating sets of a finite group

Expressing each generator in a symmetric set $S_2$ as a word in another symmetric generating set $S_1$ of the same finite group $G$ yields an explicit inequality $\gamma(S_2) \le A\,\gamma(S_1)$ between the spectral gaps of the two Cayley random walks.

Let $G$ be a finite group with $|G| \ge 2$, and let $S_1, S_2 \subseteq G \setminus \{1\}$ be two symmetric generating sets of $G$ of sizes $d_1 = |S_1| \ge 1$ and $d_2 = |S_2| \ge 1$. For each $y \in S_2$, choose a representation $y = x_1 x_2 \cdots x_{|y|}$ as a word of length $|y| \ge 1$ with letters $x_i \in S_1$, and let $N(x, y)$ be the number of times $x \in S_1$ occurs in the chosen word for $y$. Define the comparison constant

$$A := \max_{x \in S_1} \frac{d_1}{d_2} \sum_{y \in S_2} |y|\, N(x, y).$$

Then the Dirichlet forms $\mathcal{E}_{S_1}, \mathcal{E}_{S_2}$ and one-sided spectral gaps $\gamma(S_1), \gamma(S_2)$ of the uniform simple random walks on $\mathrm{Cay}(G, S_1)$ and $\mathrm{Cay}(G, S_2)$ satisfy, for every $f : G \to \mathbb{R}$,

$$\mathcal{E}_{S_2}(f, f) \le A\, \mathcal{E}_{S_1}(f, f), \qquad \gamma(S_2) \le A\, \gamma(S_1).$$

Combining this comparison inequality with the spectral relaxation-time mixing bound transfers rapid mixing from a well-understood generating set (such as all transpositions) to more constrained generating sets (such as adjacent transpositions or cycle-plus-transposition generators).

## Expansion

Statement prerequisites:

- [Regular Cayley graph](../../../Probability/random-walks/return-probabilities-of-random-walks-on-cayley-g/regular-cayley-graph.md)
- [Spectral gap of a finite Markov kernel, in Dirichlet-form terms](../../../Probability/markov-chains/dirichlet-forms/spectral-gap.md)

Proof prerequisites:

- [Regular Cayley graph](../../../Probability/random-walks/return-probabilities-of-random-walks-on-cayley-g/regular-cayley-graph.md)
- [Spectral gap of a finite Markov kernel, in Dirichlet-form terms](../../../Probability/markov-chains/dirichlet-forms/spectral-gap.md)
- [Sinclair's Poincaré hypothesis is a lower bound on the spectral gap](../../../Probability/markov-chains/dirichlet-forms/inv-le-spectral-gap-iff-poincare.md)

## Sources

- P. Diaconis and L. Saloff-Coste, *Comparison techniques for random walk on finite groups*, Ann. Probab. 21(4) (1993), 2131–2156, Section 3, Theorem 1, [DOI: 10.1214/aop/1176989013](https://doi.org/10.1214/aop/1176989013).
- D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical Society (2017), Section 13.4, [DOI: 10.1090/mbk/107](https://doi.org/10.1090/mbk/107).
