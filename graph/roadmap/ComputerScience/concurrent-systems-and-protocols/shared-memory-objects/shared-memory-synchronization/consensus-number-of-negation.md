# The negation type has consensus number one

The consensus number of `negation` is $1$. Even with arbitrarily many `negation` objects and atomic read/write registers, no choice of their initial states permits two processes to solve wait-free binary consensus. The operations available to either process include every $\operatorname{negate}(i,v)$ with $i \in \{0,1\}$ and $v \in \{0,1,2\}$, even though the consensus inputs are bits.

## Depends on

- [The negation object type](negation-object.md)
- [Shared objects with nondeterministic responses](shared-objects-with-nondeterministic-responses.md)
- [Wait-free binary consensus with nondeterministic objects](wait-free-binary-consensus.md)
- [Consensus number](../consensus-number.md)
- [Progress conditions for concurrent implementations](../progress-conditions-for-concurrent.md)

## Proof depends on

- [Process choices after pruning 1-valent responses](pruning-one-valent-responses.md)
- [Bivalence after pruning on unequal inputs](bivalence-after-pruning.md)
- [Critical nodes in two-process computation trees](critical-nodes-in-two-process-computation-trees.md)
- [Full subtrees after pruning 1-valent responses](one-fullness-after-pruning.md)
- [Valence of responses to one pending operation](valence-of-sibling-responses.md)
- [Opposite process valences at a critical node](opposite-process-valences-after-pruning.md)
- [Excluded step orders at a pruned critical node](excluded-orders-of-opposite-steps.md)
- [Critical steps share an object other than a register](critical-steps-share-a-nonregister-object.md)
- [Matching outcomes of two negation calls](matching-outcomes-of-two-negation-calls.md)

## Expansion

From unequal input bits, check the pruned critical node and choose a retained path with the process whose retained children are $0$-valent first. Apply the matching alternatives to the two pending calls on the common object, checking which process sees the same reply in each comparison. Include arbitrary legal initial states, the one-process protocol and the reduction from more than two processes.

## Sources

- W.-K. Lo and V. Hadzilacos, [“All of Us Are Smarter than Any of Us: Nondeterministic Wait-Free Hierarchies Are Not Robust”](https://www.cs.toronto.edu/~vassos/research/publications/LH01/paper.ps.gz), *SIAM Journal on Computing* 30(3), 689–728 (2000), locators in the authors’ copy linked from [Hadzilacos’s publications list](https://www.cs.toronto.edu/~vassos/research/list-of-publications.html): §§2.2–2.3, pp. 5–7 (initial states and resources), Figure 4.1, p. 9 (operations), §§6.1–6.3, Lemmas 6.1–6.5 and 6.7, pp. 14–18 (replay, valence and critical nodes), §7.2, Lemmas 7.1–7.4, pp. 20–21 (pruning), and §7.3, pp. 21–25, especially p. 22 (pending calls) and Theorem 7.10 (consensus number).
