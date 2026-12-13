# The rewrite game of a Turing machine is strongly terminating

For every [deterministic Turing machine with a left end marker](turing-machine-with-a-left-end-marker.md) $T$, [its rewrite game](rewrite-game-of-a-turing-machine.md)
$G_T$ is [strongly terminating](strongly-terminating.md): every rule $u \to v$ of $G_T$ has $|u| > |v|$. Its language
$L_T$ of starting positions is [star-free](../../../TheoryOfComputation/regular-languages/syntactic-monoids/varieties-and-algebraic-characterizations/eilenberg-varieties-pseudovarieties-and-sch-tzen/is-star-free.md).

## Depends on

- [Deterministic Turing machine with a left end marker](turing-machine-with-a-left-end-marker.md)
- [The rewrite game of a Turing machine](rewrite-game-of-a-turing-machine.md)
- [Strongly terminating](strongly-terminating.md)
- [Star-free languages](../../../TheoryOfComputation/regular-languages/syntactic-monoids/varieties-and-algebraic-characterizations/eilenberg-varieties-pseudovarieties-and-sch-tzen/is-star-free.md)

## Proof sketch

The source states that both facts may be verified. Each of the rules (2) to (9) shortens a word by
one letter and each of the halting rules (10) and (11) by two. The language $L_T$ is the product of
the one-letter languages of $\natural$, $\lhd_A$ and $q_0$ with the language of all words over
$\{\#, \beta\}$, which is the complement of the words containing another letter.

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, "Taking-and-merging games as rewrite games", *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, doi:10.23638/DMTCS-22-4-5 (checked with Crossref); read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>: Section 5, Definition 22 at its start, and Section 5.1, the sentence after the definition
  (12) of $L$.
