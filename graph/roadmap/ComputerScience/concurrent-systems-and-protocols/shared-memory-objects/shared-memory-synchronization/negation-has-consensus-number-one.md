# The negation type has consensus number one

The consensus number of `negation` is $1$. Even with arbitrarily many `negation` objects and atomic read/write registers, no choice of their initial states permits two processes to solve wait-free binary consensus. The operations available to either process include every $\operatorname{negate}(i,v)$ with $i \in \{0,1\}$ and $v \in \{0,1,2\}$, even though the consensus inputs are bits.

## Expansion

- For a putative protocol with different input bits, prune the full computation tree by removing each $1$-valent child with a sibling of the same process that is not $1$-valent, together with that child's descendants, testing valence in the full tree.
- Check that every retained node keeps at least one child per process and that the root is bivalent in the pruned tree.
- Prove that every node that is $1$-valent in the pruned tree retains its entire full subtree.
- For a process with two children in the full tree, show that if its retained children are all univalent and one is $1$-valent in the pruned tree, then both children survive and are $1$-valent there.
- For nodes of opposite valence agreeing on all objects and one process's state, verify that a solo schedule taking that process to a decision from the $0$-valent node can be replayed from the $1$-valent node.
- Rule out commutation and overwriting for steps leading to opposite valences, checking membership of the required schedules in the pruned tree.
- Show that such steps by different processes at a critical node access the same object, then exclude registers and every legal `negation` state for that object, allowing either call to use any of the three challenge values.

## Depends on

- [The negation object type](negation-object.md)
- [Shared objects with nondeterministic responses](shared-objects-with-nondeterministic-responses.md)
- [Wait-free binary consensus with nondeterministic objects](wait-free-binary-consensus.md)
- [Consensus number](../consensus-number.md)
- [Progress conditions for concurrent implementations](../progress-conditions-for-concurrent.md)

## Proof depends on

- [Critical nodes in two-process computation trees](critical-nodes-in-two-process-computation-trees.md)
- [Schedule replay in a full subtree](schedule-replay-in-a-full-subtree.md)
- [Univalence in a 1-full computation tree](univalence-in-a-one-full-computation-tree.md)

## Sources

- W.-K. Lo and V. Hadzilacos, [“All of Us Are Smarter than Any of Us: Nondeterministic Wait-Free Hierarchies Are Not Robust”](https://www.cs.toronto.edu/~vassos/research/publications/LH01/paper.ps.gz), *SIAM Journal on Computing* 30(3), 689–728 (2000), locators in the authors’ copy linked from [Hadzilacos’s publications list](https://www.cs.toronto.edu/~vassos/research/list-of-publications.html): §§2.2–2.3, pp. 5–7 (initial states and resources), Figure 4.1, p. 9 (operations), §§6.1–6.3, Lemmas 6.1–6.5 and 6.7, pp. 14–18 (replay, valence and critical nodes), §7.2, Lemmas 7.1–7.4, pp. 20–21 (pruning), and §7.3, pp. 21–25, especially p. 22 (pending calls) and Theorem 7.10 (consensus number).
