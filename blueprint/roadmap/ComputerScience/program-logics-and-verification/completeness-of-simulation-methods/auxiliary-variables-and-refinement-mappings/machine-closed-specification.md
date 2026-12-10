# Machine-closed specification

This page defines when a specification's supplementary property adds no safety constraint to the specification's state machine. Abadi and Lamport call such specifications machine closed.

Let $S = (\Sigma, F, N, L)$ be a [specification](../../refinement/refinement-mappings-prove-implementation.md). Here $\Sigma$ is its state space, $F \subseteq \Sigma$ is its set of initial states, $N \subseteq \Sigma \times \Sigma$ is its next-state relation and $L$ is its supplementary property. A behavior is an infinite sequence of states, and a stuttering step is a step that leaves the state unchanged.

The state machine of $S$ is $(\Sigma, F, N)$. Its machine property $M$ is the set of behaviors that start in $F$ and each of whose steps is in $N$ or is a stuttering step.

Let $\overline{X}$ denote the closure of a set of behaviors $X$, the set of behaviors all of whose finite prefixes are prefixes of behaviors in $X$. A property is a set of behaviors closed under adding and removing stuttering steps. A property is a safety property if it equals its closure.

**Definition.** $S$ is *machine closed* if $M = \overline{M \cap L}$: the supplementary property specifies no safety property beyond the state machine.

## Depends on

- [Refinement mappings prove implementation](../../refinement/refinement-mappings-prove-implementation.md)

## Proof depends on

None.

## Sources

- M. Abadi and L. Lamport, "The existence of refinement mappings", *Theoretical Computer Science* 82(2):253–284, 1991, <https://doi.org/10.1016/0304-3975(91)90224-P>; the numbered locators refer to the research report version, SRC Research Report 29, Digital Equipment Corporation, 1988, <https://lamport.azurewebsites.net/pubs/abadi-existence.pdf>, Section 2.
