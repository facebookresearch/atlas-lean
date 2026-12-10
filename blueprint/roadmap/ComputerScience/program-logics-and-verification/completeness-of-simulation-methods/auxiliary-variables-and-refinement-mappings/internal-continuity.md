# Internal continuity

This page defines when membership of a behavior in a specification's property is already settled by the behavior's finite prefixes together with its externally visible part. Abadi and Lamport call such a property or specification internally continuous.

Let $S = (\Sigma, F, N, L)$ be a [specification](../../refinement/refinement-mappings-prove-implementation.md). Its state space $\Sigma = \Sigma_E \times \Sigma_I$ is the product of an externally visible component $\Sigma_E$ and an internal component $\Sigma_I$. The specification has a set of initial states $F \subseteq \Sigma$, a next-state relation $N \subseteq \Sigma \times \Sigma$ and a supplementary property $L$.

A behavior is an infinite sequence of states, and a stuttering step is a step that leaves the state unchanged. The externally visible projection of a behavior replaces each state by its component in $\Sigma_E$.

The machine property $M$ is the set of behaviors that start in $F$ and each of whose steps is in $N$ or is a stuttering step. The property of $S$ is $P = M \cap L$. The induced externally visible property $O$ is the set of behaviors over $\Sigma_E$ that equal, up to the removal of stuttering steps, the externally visible projection of a behavior in $P$.

Let $\overline{X}$ denote the closure of a set of behaviors $X$, the set of behaviors all of whose finite prefixes are prefixes of behaviors in $X$.

**Definition.** A property $P$ is *internally continuous* if every behavior $\sigma$ whose externally visible projection lies in $O$ and which lies in $\overline{P}$ lies in $P$. $S$ is internally continuous if its property is.

## Depends on

- [Refinement mappings prove implementation](../../refinement/refinement-mappings-prove-implementation.md)

## Proof depends on

None.

## Sources

- M. Abadi and L. Lamport, "The existence of refinement mappings", *Theoretical Computer Science* 82(2):253–284, 1991, <https://doi.org/10.1016/0304-3975(91)90224-P>; the numbered locators refer to the research report version, SRC Research Report 29, Digital Equipment Corporation, 1988, <https://lamport.azurewebsites.net/pubs/abadi-existence.pdf>, Section 6, Definition 2.
