# Every argumentation framework has a preferred extension; stable extensions are preferred

Credulous acceptance is always possible: any admissible position can be enlarged to a maximal one, so every argumentation framework has a preferred extension. The stronger notion of a stable extension, a conflict-free set that attacks everything outside it, is always preferred but need not exist.

**Fundamental lemma.** Let $S$ be admissible and let $A,A'$ be acceptable with respect to $S$. Then $S\cup\{A\}$ is admissible and $A'$ is acceptable with respect to $S\cup\{A\}$.

**Theorem.** Let $\mathrm{AF}$ be an argumentation framework.

1. The admissible sets of $\mathrm{AF}$ form a complete partial order under inclusion (Dung, Theorem 11(1)): the order is directed-complete and its least element is $\emptyset$. Here *directed* means nonempty and containing an upper bound for each pair of its members; *directed-complete* means that every directed family has a least upper bound (Abramsky and Jung, Definitions 2.1.8 and 2.1.13).
2. Every admissible set is contained in some preferred extension.
3. Consequently, since $\emptyset$ is admissible, $\mathrm{AF}$ has at least one preferred extension.

**Stable extensions.** A conflict-free set $S$ is a *stable extension* if it attacks every argument not in $S$; equivalently, $S=\{A : A \text{ is not attacked by } S\}$. Every stable extension is a preferred extension, but not conversely: for $\mathrm{AR}=\{A\}$ with $A$ attacking $A$, the empty set is preferred and not stable, and this framework has no stable extension.

**Examples and limits.**

- In the Nixon diamond the two preferred extensions $\{A\}$ and $\{B\}$ are also the stable extensions.
- The framework of the logic program $p\leftarrow\mathrm{not}\ p$ is of the self-attacking kind, so stable semantics is undefined for it while preferred semantics is not.
- For a cooperative n-person game, taking imputations as arguments and domination as attack, the von Neumann–Morgenstern solutions are exactly the stable extensions; since Lucas constructed a ten-person game with no such solution, stable extensions need not exist even for meaningful frameworks, whereas preferred extensions always do. Stable extensions also capture solutions of the stable marriage problem and, for frameworks built from default theories, Reiter's extensions.

## Depends on

- [Abstract argumentation frameworks and admissible sets](abstract-argumentation-framework.md)

## Proof depends on

- [Zorn's lemma](../../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md)
- [Abstract argumentation frameworks and admissible sets](abstract-argumentation-framework.md)

## Expansion

Theorem 11 states completeness; the following argument identifies the supremum. Let $\mathcal D$ be a directed family of admissible sets and put $U=\bigcup\mathcal D$. Any two arguments of $U$ occur together in some member of $\mathcal D$, by directedness, so they do not attack each other. Each argument of $U$ belongs to an admissible member; its defenders there also belong to $U$. Thus $U$ is admissible. Every upper bound for the family contains its union, so $U$ is the least upper bound. Every nonempty chain is directed. For part 2, apply Zorn's lemma to the admissible supersets of the given admissible set: their nonempty chains have union upper bounds, and the given set bounds the empty chain. The game-theoretic and default-logic correspondences in the last example are cited only; each would need its own page (n-person cooperative games and stable solutions; Reiter default extensions).

## Sources

- S. Abramsky and A. Jung, “Domain Theory”, in *Handbook of Logic in Computer Science*, vol. 3 (1994), corrected electronic version, §2.1.4, Definition 2.1.8 (directed sets, with nonempty chains as examples), and §2.1.5, Definition 2.1.13 (directed-complete partial orders). These definitions specify the order-theoretic terminology; Dung's theorem below concerns admissible sets.

- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), §2.1: Lemma 10 (Fundamental Lemma) with proof, Theorem 11 (p. 327), Corollary 12, Definition 13 (stable extension), Lemma 14, Lemma 15 with its counterexample; §2.3: footnote 7 (the program p ← not p, p. 331); §3.1 Theorem 37 (von Neumann–Morgenstern solutions are the stable extensions of (IMP, attacks)) and the discussion of Lucas's game without such a solution; §3.2 Theorem 39 (stable marriage); §4.1 Theorem 43 (Reiter extensions, pp. 340–341).
