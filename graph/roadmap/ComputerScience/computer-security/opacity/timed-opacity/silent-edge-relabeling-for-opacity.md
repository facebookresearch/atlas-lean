# Relabeling silent edges preserves location opacity

Let $A$ be a timed automaton with action alphabet $\Sigma$, silent label $\tau$, and a set $H$ of secret locations. Assume that for each location, clock valuation, and letter $a\in\Sigma$, at most one outgoing $a$-edge has a satisfied guard. Construct $A'$ by replacing the label of each silent edge with a separate fresh letter outside $\Sigma\cup\{\tau\}$, leaving its endpoints, guard, and resets unchanged. Then $A'$ is deterministic: it has no silent edges and at most one enabled edge for any fixed location, valuation, and letter. With observable alphabet $\Sigma$ in both automata, $H$ is location-opaque in $A$ if and only if it is location-opaque in $A'$.

## Depends on

- [Location-based opacity for timed automata](location-based-timed-opacity.md)

## Proof depends on

None.

## Sources

- Franck Cassez, "The dark side of timed opacity", Advances in Information Security and Assurance (ISA 2009), doi:10.1007/978-3-642-02617-1_3, Section 4.1, proof of Theorem 2.
