# Packages and composition in state-separating proofs

In *state-separating proofs*, a *package* is a stateful probabilistic program with an exported interface (oracles it offers) and an imported interface (oracles it calls); its state variables start from given default initial values. Packages compose *sequentially*, $P \circ Q$, when their states are disjoint, by answering the imports of $P$ with the exports of $Q$, and *in parallel*, $P \parallel Q$, when their exported interfaces and their states are disjoint, by placing them side by side; $\mathrm{par}_m(P) = P_1 \parallel \dots \parallel P_m$ composes in parallel $m$ instances of $P$, the $i$-th with every oracle name indexed by $i$. A *closed* package has no imports; a *game* is a closed package and an *adversary* is a program calling its exports and outputting a bit. The advantage of an adversary $\mathcal{A}$ against a game pair $(G_0, G_1)$, two games with the same oracles, is the difference between the probabilities that $\mathcal{A} \circ G_0$ and $\mathcal{A} \circ G_1$ output $1$.

## Depends on

- [Adaptive oracle algorithms](../oracle-algorithms/oracle-comp.md)
- [Distinguishing advantage](../games-and-advantages/advantage.md)

## Remarks

**The source's version.** "We assume given default initial values for all state variables, e.g. $T \leftarrow \emptyset$." (Brzuska et al., ASIACRYPT 2018, Section 2.1, Definition 1 (Pseudo-Code))

**The source's claims beyond the statement above.** "Also note that including indices in oracle names assures that instances of the same package have disjoint output interfaces which is necessary for their parallel composition." (Brzuska et al., ASIACRYPT 2018, Section 5, after Definition 16 (Multi-Instance Operator))

## Sources

- Chris Brzuska et al., "State Separation for Code-Based Game-Playing Proofs", Advances in Cryptology – ASIACRYPT 2018, 2018, Section 2 (Definitions 1, 3, 4, 6, 7 and 8) and Section 5 (Definitions 15 and 16), <https://doi.org/10.1007/978-3-030-03332-3_9>.
