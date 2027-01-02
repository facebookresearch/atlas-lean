# Best anti-frames recover the footprint of an action sequence

Consider a nonempty finite sequence $C$ of actions without parameters, each supplied with a specification $\{P_\alpha\}\,\alpha\,\{Q_\alpha\}$. The assertions are arbitrary sets of stack and heap pairs, not just symbolic heaps. Require each $P_\alpha$ to be precise: at a fixed stack, at most one subheap of any given heap satisfies it.

For an action $\alpha$ and a nonempty suffix $R$, define safety and the footprint recursively as in Definition 4.10:

$$\begin{aligned}
\mathrm{safe}(\alpha)&=P_\alpha\ast\mathit{true},\\
\mathrm{safe}(\alpha;R)&=P_\alpha\ast(Q_\alpha\mathrel{-\!\!\ast}\mathrm{safe}(R)),\\
\mathrm{foot}(C)&=\min(\mathrm{safe}(C)).
\end{aligned}$$

Here $\mathit{true}$ admits every state, $\mathrel{-\!\!\ast}$ is separating implication and $\min$ keeps just the states with no strictly smaller satisfying heap at the same stack.

Let $P_C$ be the precondition of the canonical specification. The source uses this specification without a separate definition; the recursion below is the one its proof of Theorem 4.11 uses. For one action $P_C$ is the given precondition. At a step $\alpha;R$ it is $P_\alpha\ast M$, where the bi-abductive prover chooses the anti-frame $M$ for

$$Q_\alpha\ast M\models P_R\ast\mathit{true}.$$

**Theorem 4.11.** If every such choice is a best solution in the spatial order $\precsim$ of §3.3.1, then

$$P_C=\mathrm{foot}(C).$$

## Depends on

- [Precise predicates](../abstract-separation-logic/precise-predicates.md)
- [Separating implication](../separating-implication-and-small-axioms/separating-implication.md)
- [Bi-abduction](bi-abduction.md)
- [Minimal solutions of abduction in separation logic](minimal-solutions-of-separation-logic-abduction.md)
- [Local actions](../abstract-separation-logic/local-actions.md)

## Proof depends on

- [Minimal solutions of abduction in separation logic](minimal-solutions-of-separation-logic-abduction.md)

## Sources

- C. Calcagno, D. Distefano, P. W. O'Hearn and H. Yang, [*Compositional Shape Analysis by Means of Bi-Abduction*](https://www.cs.ox.ac.uk/files/4078/jacm11-biabduction-submitted.pdf), accepted manuscript for the *Journal of the ACM*, May 2011, §3.3, p. 23 (predicates and separating implication), §3.3.1, pp. 23–25, Definition 3.9 and Theorem 3.13 (order, minimal states and best solution), and §4.2.4, pp. 49–50, Definitions 4.9–4.10 and Theorem 4.11 with its proof (sequence model, canonical precondition and equality).
