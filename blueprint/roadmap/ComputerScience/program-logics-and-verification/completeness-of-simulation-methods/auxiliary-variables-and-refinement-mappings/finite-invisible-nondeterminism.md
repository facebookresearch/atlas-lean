# Finite invisible nondeterminism

This page defines when the internal part of a specification can make only finitely many choices that are invisible from outside, for each finite stretch of externally visible behavior. Abadi and Lamport call such a property or specification fin.

Let $S = (\Sigma, F, N, L)$ be a [specification](../../refinement/refinement-mappings-prove-implementation.md). Its state space $\Sigma = \Sigma_E \times \Sigma_I$ is the product of an externally visible component $\Sigma_E$ and an internal component $\Sigma_I$. The specification has a set of initial states $F \subseteq \Sigma$, a next-state relation $N \subseteq \Sigma \times \Sigma$ and a supplementary property $L$.

A behavior is an infinite sequence of states, and a stuttering step is a step that leaves the state unchanged. The projection of a behavior or of a finite sequence of states replaces each state by its component in $\Sigma_E$.

The machine property $M$ is the set of behaviors that start in $F$ and each of whose steps is in $N$ or is a stuttering step. The property of $S$ is $P = M \cap L$. The induced externally visible property $O$ is the set of behaviors over $\Sigma_E$ that equal, up to the removal of stuttering steps, the projection of a behavior in $P$. The behaviors in $O$ are the externally visible behaviors.

**Definition.** A property $P$ is *finitely invisibly nondeterministic* (fin) if for every externally visible behavior $\sigma \in O$ and every $n \ge 0$, the prefix of $\sigma$ of length $n$ is the projection of only finitely many finite prefixes of behaviors in $P$, up to the removal of stuttering steps. $S$ is fin if its property $P$ is.

## Depends on

- [Refinement mappings prove implementation](../../refinement/refinement-mappings-prove-implementation.md)

## Proof depends on

None.

## Sources

- M. Abadi and L. Lamport, "The existence of refinement mappings", *Theoretical Computer Science* 82(2):253–284, 1991, <https://doi.org/10.1016/0304-3975(91)90224-P>; the numbered locators refer to the research report version, SRC Research Report 29, Digital Equipment Corporation, 1988, <https://lamport.azurewebsites.net/pubs/abadi-existence.pdf>, Section 3, Definition 1.
