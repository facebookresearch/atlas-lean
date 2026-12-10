# Safety specifications are internally continuous

This page asks whether a specification whose property is a safety property automatically has the internal continuity condition that Abadi and Lamport use to build refinement mappings.

Let $S = (\Sigma, F, N, L)$ be a [specification](../../refinement/refinement-mappings-prove-implementation.md). Its state space $\Sigma = \Sigma_E \times \Sigma_I$ has an externally visible component $\Sigma_E$ and an internal component $\Sigma_I$. The specification has a set of initial states $F$, a next-state relation $N$ and a supplementary property $L$.

The specification has three associated sets of behaviors:

- The machine property $M$ is the set of behaviors that start in $F$ and each of whose steps is in $N$ or is a stuttering step, that is, a step that leaves the state unchanged.
- The property of $S$ is $P = M \cap L$.
- The induced externally visible property $O$ is the set of behaviors over $\Sigma_E$ that equal, up to the removal of stuttering steps, the projection onto $\Sigma_E$ of a behavior in $P$.

A property is a set of behaviors closed under adding and removing stuttering steps. Let $\overline{X}$ denote the closure of a set of behaviors $X$, the set of behaviors all of whose finite prefixes are prefixes of behaviors in $X$. A property $Q$ is a safety property if $Q = \overline{Q}$. A specification of a safety property is here a specification $S$ whose property $P$ is a safety property, that is, $P = \overline{P}$.

$S$ is internally continuous, as defined in [Internal continuity](internal-continuity.md), if every behavior $\sigma$ whose projection onto $\Sigma_E$ lies in $O$ and which lies in $\overline{P}$ lies in $P$.

**Theorem.** Every specification of a safety property is internally continuous: if the property $P$ of $S$ is a safety property, then $S$ is internally continuous.

## Depends on

- [Refinement mappings prove implementation](../../refinement/refinement-mappings-prove-implementation.md)
- [Internal continuity](internal-continuity.md)

## Proof depends on

None.

## Sources

- M. Abadi and L. Lamport, "The existence of refinement mappings", *Theoretical Computer Science* 82(2):253–284, 1991, <https://doi.org/10.1016/0304-3975(91)90224-P>; the numbered locators refer to the research report version, SRC Research Report 29, Digital Equipment Corporation, 1988, <https://lamport.azurewebsites.net/pubs/abadi-existence.pdf>, Section 1 (Introduction).
