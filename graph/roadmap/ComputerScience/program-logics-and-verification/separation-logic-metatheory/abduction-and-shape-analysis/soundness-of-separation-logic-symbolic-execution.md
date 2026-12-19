# Soundness of separation-logic symbolic execution

Every symbolic execution judgment $\Delta \Downarrow_C \mathcal{S}$ produced by sound rearrangement, small-axiom transitions, and sound frame inference over-approximates all concrete executions of $C$ starting from any store-heap pair satisfying $\Delta$, and absence of $\top_{\mathrm{fault}}$ in $\mathcal{S}$ guarantees memory safety.

Let $\llbracket \Delta \rrbracket$ denote the set of concrete store-heap pairs $(s, h)$ satisfying the symbolic heap $\Delta$, and write $\llbracket \mathcal{S} \rrbracket = \bigcup_{\Delta' \in \mathcal{S}} \llbracket \Delta' \rrbracket$ for a finite set $\mathcal{S}$ of post-heaps. Suppose the rearrangement rules preserve concrete denotation ($\llbracket \Delta \rrbracket \subseteq \bigcup_i \llbracket \Delta_i \rrbracket$) and the frame-inference oracle is sound ($\mathrm{Frame}(\Delta, P) = F \implies \Delta \models P \ast F$). Then for every command $C$ and symbolic heap $\Delta$:

1. **Fault soundness**: if $\top_{\mathrm{fault}} \notin \mathcal{S}$, then no concrete execution of $C$ from any $(s, h) \in \llbracket \Delta \rrbracket$ faults (no null dereference, dangling access, or double free).
2. **Post-state soundness**: every concrete terminating execution $(C, s, h) \to^* (\mathrm{skip}, s', h')$ from $(s, h) \in \llbracket \Delta \rrbracket$ satisfies $(s', h') \in \llbracket \mathcal{S} \rrbracket$.

Combined with a sound abstraction operator ($\Delta \models \mathrm{abs}(\Delta)$) to guarantee fixed-point convergence at loops, symbolic execution yields a sound abstract interpreter for heap memory safety.

## Depends on

- [Symbolic execution with separation logic](symbolic-execution-with-separation-logic.md)
- [Frame rule soundness is equivalent to safety monotonicity and the frame property](../operational-locality/frame-rule-soundness-and-operational-locality.md)

## Proof depends on

- [Symbolic execution with separation logic](symbolic-execution-with-separation-logic.md)
- [Frame rule soundness is equivalent to safety monotonicity and the frame property](../operational-locality/frame-rule-soundness-and-operational-locality.md)

## Sources

- J. Berdine, C. Calcagno and S. Ishtiaq, "SLAYER: Memory Safety for Systems-Level Code", *Proceedings of CAV 2011*, LNCS 6806, Springer, 2011, pp. 178–183, [DOI 10.1007/978-3-642-22110-1_15](https://doi.org/10.1007/978-3-642-22110-1_15), Section 3.
