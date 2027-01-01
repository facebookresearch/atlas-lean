# Stable strategy-proof mechanisms are cumulative offer

In many-to-one matching with contracts, three conditions on hospitals' choice functions make the cumulative offer mechanism the unique stable and strategy-proof mechanism, and in sufficiently rich markets no weaker domain guarantees one.

**Setting.** Finite sets $D$ of doctors and $H$ of hospitals and a finite set $X$ of contracts, each naming one doctor $d(x)$ and one hospital $h(x)$. Each doctor has a strict preference over her contracts and the null contract (unit demand). Each hospital $h$ has a fixed choice function $C_h$ with $C_h(Y)\subseteq Y_h$ containing at most one contract per doctor and satisfying irrelevance of rejected contracts: if $C_h(Y)\subseteq Z\subseteq Y$, then $C_h(Z)=C_h(Y)$. An outcome $A$ is stable if it is individually rational for all agents and there is no hospital $h$ and nonempty $Z\subseteq X_h\setminus A$ with $Z\subseteq C_h(A\cup Z)$ such that each $z\in Z$ is the most preferred option of $d(z)$ among her contracts in $A\cup Z$ and the null contract. A mechanism maps doctors' reported preferences to outcomes; it is strategy-proof if no doctor gains by misreporting.

**Definitions.** In the cumulative offer process, at each step a doctor none of whose offers is currently held proposes her best acceptable contract not yet proposed, and each hospital holds $C_h$ of all offers it has received; the outcome is the union of held contracts when no doctor proposes. An observable offer process for $h$ is a sequence of distinct $x^1,\dots,x^M\in X_h$ such that $d(x^m)$ has no contract in $C_h(\{x^1,\dots,x^{m-1}\})$. The choice function $C_h$ is observably substitutable if along every such process a contract not chosen at some step is never chosen later; observably size monotonic if $|C_h(\{x^1,\dots,x^m\})|$ weakly increases along every such process; and non-manipulable via contractual terms if, whenever all other hospitals have unit-demand choice functions, no doctor obtains a strictly better contract with $h$ by misreporting her ranking of contracts with $h$ in the cumulative offer mechanism.

**Theorem (Hatfield, Kominers and Westkamp 2021).** (i) If every hospital's choice function is observably substitutable, observably size monotonic and non-manipulable via contractual terms, the cumulative offer mechanism is order independent, stable and strategy-proof, and it is the unique stable and strategy-proof mechanism. (ii) If some hospital's choice function fails one of the three conditions, then after adding suitable hospitals and contracts there are unit-demand choice functions for the other hospitals under which no stable and strategy-proof mechanism exists. In a fixed market this can fail: a sole hospital with one contract per doctor that chooses doctor $3$ alone when available, and otherwise all available of doctors $1$ and $2$, is not observably size monotonic, yet choosing from the willing doctors is stable and strategy-proof.

## Expansion

- Observable substitutability makes the cumulative offer outcome independent of proposal order and stable.
- Observable size monotonicity and non-manipulability via contractual terms adapt the Hatfield-Milgrom incentive argument to prove strategy-proofness.
- Uniqueness: any stable strategy-proof mechanism agrees with the cumulative offer outcome, by induction on the length of doctors' reported lists.
- Maximality: from a violation of each condition, add unit-demand competitors yielding a profile with no stable strategy-proof selection.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Hatfield, Kominers and Westkamp, Stability, Strategy-Proofness, and Cumulative Offer Mechanisms, The Review of Economic Studies 88 (2021), 1457-1502](https://doi.org/10.1093/restud/rdaa052)
