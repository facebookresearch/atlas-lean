# Preferred extensions are complete extensions

Let $\mathrm{AF}$ be an [argumentation framework](abstract-argumentation-framework.md). Every preferred extension of $\mathrm{AF}$ is a [complete extension](complete-extensions-are-the-fixed-points-of-the-characteristic-function.md), but not conversely: in the Nixon diamond, $\mathrm{AR} = \{A, B\}$ with $A$ and $B$ attacking each other, the empty set is a complete extension and is not preferred.

## Proof

Let $E$ be a preferred extension. It is admissible, so $E \subseteq F_{\mathrm{AF}}(E)$. The set $F_{\mathrm{AF}}(E)$ is conflict-free: if $A, A' \in F_{\mathrm{AF}}(E)$ and $A$ attacks $A'$, then some $B \in E$ attacks $A$, so some $B' \in E$ attacks $B$, contradicting that $E$ is conflict-free. By monotonicity $F_{\mathrm{AF}}(E) \subseteq F_{\mathrm{AF}}(F_{\mathrm{AF}}(E))$, so it is admissible; by maximality of $E$, $E = F_{\mathrm{AF}}(E)$, that is, $E$ is complete. In the Nixon diamond no argument is acceptable with respect to $\emptyset$, since each is attacked by an argument that $\emptyset$ does not attack, so $\emptyset$ is complete; but $\{A\}$ is admissible, so $\emptyset$ is not preferred.

## Depends on

- [Abstract argumentation frameworks and admissible sets](abstract-argumentation-framework.md)
- [Complete extensions are the conflict-free fixed points of the characteristic function](complete-extensions-are-the-fixed-points-of-the-characteristic-function.md)

## Proof depends on

- [The characteristic function of an argumentation framework is monotone](characteristic-function-of-an-argumentation-framework.md)

## Sources

- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), §2.2: Theorem 25(1) and its proof (the fixpoint definition of complete extensions; the Nixon diamond as the counterexample to the converse).
