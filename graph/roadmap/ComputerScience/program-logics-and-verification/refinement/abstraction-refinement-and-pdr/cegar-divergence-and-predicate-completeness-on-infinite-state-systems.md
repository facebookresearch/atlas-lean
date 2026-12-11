# CEGAR divergence and predicate completeness on infinite-state transition systems

Over infinite-state transition systems, predicate-abstraction CEGAR can diverge by discovering an infinite sequence of non-inductive predicates on a safe program, whereas whenever the predicate vocabulary can express a safe inductive invariant, exact Boolean predicate abstraction proves safety in a single pass.

Let $(S, I, T)$ be a transition system with safe state set $P_{\mathrm{safe}} \subseteq S$, and consider [Boolean predicate abstraction](predicate-abstraction-boolean-and-cartesian.md) over finite predicate sets $P$.

1. **Relative completeness given an expressible invariant.** Suppose there exists a finite predicate tuple $P = (p_1, \dots, p_k)$ and a Boolean combination $J = \gamma_{\mathcal{B}}(B)$ ($B \in \mathcal{B}(P)$) such that $J$ is a safe [inductive invariant](../../safety-verification/safety-by-inductive-invariants.md): $I \subseteq J$, $\mathrm{post}_T(J) \subseteq J$, and $J \subseteq P_{\mathrm{safe}}$. Then the least fixed point $B^* \in \mathcal{B}(P)$ of the optimal Boolean abstract post-image $\mathrm{post}^\sharp_{\mathcal{B}} = \alpha_{\mathcal{B}} \circ \mathrm{post}_T \circ \gamma_{\mathcal{B}}$ starting from $\alpha_{\mathcal{B}}(I)$ satisfies $B^* \subseteq B$, hence $\gamma_{\mathcal{B}}(B^*) \subseteq J \subseteq P_{\mathrm{safe}}$. Therefore exact Boolean predicate abstraction over $P$ verifies safety in one model-checking pass without further refinement.
2. **Divergence over infinite state spaces.** Drop the finiteness assumption on $S$ required by [finite-state CEGAR termination](../../safety-verification/counterexample-guided-abstraction-refinement.md). For the safe integer program `x = i; y = j; while (x != 0) { x--; y--; } if (i == j) assert (y == 0);`, computing weakest preconditions along counterexamples that traverse the loop $0, 1, 2, \dots$ times yields the diverging predicate sequence $i = j$, $x = 0$, $y = 0$, $i = 0$, $j = 0$, then $x = 1$, $y = 1$, $i = 1$, $j = 1$, and so on; unguided interpolant-based refinement can diverge in the same way as the number of loop iterations grows, whereas the three predicates $i = j$, $x = 0$, and $x = y$ suffice (expressing the loop invariant $i = j \Rightarrow x = y$).

Restricting interpolation to a language of bounded numeric constants (and splitting predicate discovery across an increasing sequence of finite predicate languages) restores relative completeness whenever an inductive invariant exists in the union of those languages.

## Depends on

- [Boolean and Cartesian predicate abstraction](predicate-abstraction-boolean-and-cartesian.md)
- [Counterexample-guided abstraction refinement](../../safety-verification/counterexample-guided-abstraction-refinement.md)
- [Safety by inductive invariants](../../safety-verification/safety-by-inductive-invariants.md)

## Proof depends on

- [Boolean and Cartesian predicate abstraction](predicate-abstraction-boolean-and-cartesian.md)
- [Existential abstraction preserves ACTL*](../../safety-verification/existential-abstraction-preserves-actl.md)
- [Safety by inductive invariants](../../safety-verification/safety-by-inductive-invariants.md)

## Sources

- R. Jhala and K. L. McMillan, "A practical and complete approach to predicate refinement", *TACAS 2006*, LNCS 3920, Springer, 2006, pp. 459–473, Sections 1–3, <https://doi.org/10.1007/11691372_33>
- E. Clarke, O. Grumberg, S. Jha, Y. Lu, and H. Veith, "Counterexample-guided abstraction refinement for symbolic model checking", *Journal of the ACM* 50(5):752–794, 2003, <https://doi.org/10.1145/876638.876643>
