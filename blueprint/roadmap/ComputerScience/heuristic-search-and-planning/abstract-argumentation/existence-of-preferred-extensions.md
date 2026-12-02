# Every argumentation framework has a preferred extension; stable extensions are preferred

Credulous acceptance is always possible: any admissible position can be enlarged to a maximal one, so every argumentation framework has a preferred extension. The stronger notion of a stable extension, a conflict-free set that attacks everything outside it, is always preferred but need not exist.

**Fundamental lemma.** Let $S$ be admissible and let $A,A'$ be acceptable with respect to $S$. Then $S\cup\{A\}$ is admissible and $A'$ is acceptable with respect to $S\cup\{A\}$.

**Theorem.** Let $\mathrm{AF}$ be an argumentation framework.

1. The admissible sets of $\mathrm{AF}$, ordered by inclusion, form a complete partial order.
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

- [Zorn's lemma](../../../Order/ordered-sets/zorns-lemma.md)
- [Abstract argumentation frameworks and admissible sets](abstract-argumentation-framework.md)

## Expansion

Part 2 extends an admissible set to a maximal one; the source derives it from the fundamental lemma and part 1 (the union of a chain of admissible sets is admissible), and the maximal element comes from Zorn's lemma, which has a page. The game-theoretic and default-logic correspondences in the last example are cited only; each would need its own page (n-person cooperative games and stable solutions; Reiter default extensions).

## Sources

- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), §2.1: Lemma 10 (Fundamental Lemma) with proof, Theorem 11, Corollary 12, Definition 13 (stable extension), Lemma 14, Lemma 15 with its counterexample; footnote 7 (the program p ← not p); §3.1 Theorem 37 (von Neumann–Morgenstern solutions are the stable extensions of (IMP, attacks)) and the discussion of Lucas's game without such a solution; §3.2 Theorem 39 (stable marriage); §4.2 Theorem 43 (Reiter extensions).
