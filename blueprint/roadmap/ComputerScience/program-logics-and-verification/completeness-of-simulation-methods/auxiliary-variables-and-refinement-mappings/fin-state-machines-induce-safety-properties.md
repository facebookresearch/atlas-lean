# Fin state machines induce safety properties

This page asks what kind of externally visible property a state machine induces when its internal part makes only finitely many invisible choices for each finite stretch of externally visible behavior.

Let $S = (\Sigma, F, N, L)$ be a [specification](../../refinement/refinement-mappings-prove-implementation.md). Its state space $\Sigma = \Sigma_E \times \Sigma_I$ has an externally visible component $\Sigma_E$ and an internal component $\Sigma_I$. The specification has a set of initial states $F$, a next-state relation $N$ and a supplementary property $L$.

The specification has three associated sets of behaviors:

- The machine property $M$ is the set of behaviors that start in $F$ and each of whose steps is in $N$ or is a stuttering step, that is, a step that leaves the state unchanged.
- The property of $S$ is $P = M \cap L$.
- The induced externally visible property $O$ is the set of behaviors over $\Sigma_E$ that equal, up to the removal of stuttering steps, the projection onto $\Sigma_E$ of a behavior in $P$.

A state machine $(\Sigma, F, N)$ is the specification with $L$ the set of all behaviors, so that $P = M$. The externally visible property it induces is $O$.

The state machine is fin, as defined in [Finite invisible nondeterminism](finite-invisible-nondeterminism.md), if for every $\sigma \in O$ and every $n \ge 0$, the prefix of $\sigma$ of length $n$ is the projection of only finitely many finite prefixes of behaviors in $M$, up to the removal of stuttering steps.

A property is a set of behaviors closed under adding and removing stuttering steps. Let $\overline{X}$ denote the closure of a set of behaviors $X$, the set of behaviors all of whose finite prefixes are prefixes of behaviors in $X$. A property $Q$ is a safety property if $Q = \overline{Q}$.

**Proposition.** For a fin state machine, the externally visible property it induces is a safety property.

## Depends on

- [Refinement mappings prove implementation](../../refinement/refinement-mappings-prove-implementation.md)
- [Finite invisible nondeterminism](finite-invisible-nondeterminism.md)

## Proof depends on

None.

## Sources

- M. Abadi and L. Lamport, "The existence of refinement mappings", *Theoretical Computer Science* 82(2):253–284, 1991, <https://doi.org/10.1016/0304-3975(91)90224-P>; the numbered locators refer to the research report version, SRC Research Report 29, Digital Equipment Corporation, 1988, <https://lamport.azurewebsites.net/pubs/abadi-existence.pdf>, Section 3, Proposition 2.
