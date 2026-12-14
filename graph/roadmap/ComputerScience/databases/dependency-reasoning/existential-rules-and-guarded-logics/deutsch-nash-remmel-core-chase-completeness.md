# Deutsch-Nash-Remmel: the core chase is complete for finite universal models

The core chase, which applies all active triggers in parallel and then replaces the instance by its core, terminates exactly when a finite universal model exists, while termination of the standard chase on a given instance is undecidable.

**Theorem (Deutsch, Nash and Remmel, 2008).** Let $\Sigma$ be a finite set of tuple-generating and equality-generating dependencies and $I$ a finite instance such that $I \cup \Sigma$ has a model. A *universal model* of $I$ and $\Sigma$ is a model $U \supseteq I$ of $\Sigma$, possibly with labelled nulls, that has a homomorphism fixing the constants of $I$ into every model of $I \cup \Sigma$. The *core chase* starts from $J_0 = I$ and builds $J_{n+1}$ by applying to $J_n$, in parallel, a chase step for every trigger active in $J_n$ and then taking the core of the result; it *terminates* if some $J_n$ is a model of $\Sigma$.

1. The core chase of $I$ with $\Sigma$ terminates if and only if $I$ and $\Sigma$ have a finite universal model, and when it terminates its result is the core of every finite universal model, unique up to isomorphism.
2. For a given finite set of tuple-generating dependencies $\Sigma$ and a given finite instance $I$, it is undecidable whether some standard chase sequence of $I$ with $\Sigma$ terminates, and it is undecidable whether every standard chase sequence of $I$ with $\Sigma$ terminates.

These are fixed-instance problems; the all-instance termination classes are on main.

## Expansion

For part 1, every stage $J_n$ maps homomorphically into every model fixing constants, by induction on $n$. Suppose $U$ is a finite universal model. The stages form a fair parallel chase, so their limit $J_\omega$ (taken up to the homomorphic equivalences introduced by cores) is a universal model, and $U$ maps homomorphically into $J_\omega$; its image is finite, hence lies in some finite stage, so $U$ maps into some $J_n$. Then $J_n$ and $U$ are homomorphically equivalent, their cores are isomorphic, and the core of $U$ is a model (a retract of a model of these dependencies is a model); since $J_n$ is a core, $J_n$ is isomorphic to the core of $U$ and is a model, so the chase terminates there. Homomorphisms from stages into a finite model alone would not suffice, since they do not bound the size of stages (a long oriented path maps into a single loop). Conversely a terminating core chase yields a finite model that maps into all models. Part 2 is a reduction from the halting problem: a set of TGDs built from a Turing machine, together with an instance encoding its start configuration, has a terminating chase sequence, respectively only terminating sequences, exactly when the machine halts.

Key unstated prerequisites needed before this node is ready for formalization:

- The standard and core chase procedures for tuple- and equality-generating dependencies, including failure on constant clashes.
- Cores of finite instances with nulls and their uniqueness up to isomorphism.
- A Turing-machine simulation by dependencies for the undecidability of termination.

## Depends on

- [Chase variants and their termination classes](../chase-termination/chase-variants-and-termination-classes.md)
- [Successful terminating chases yield universal models](../../dependencies-and-the-chase/successful-terminating-chases-yield-universal-models.md)
- [Tuple- and equality-generating dependencies and the chase](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)

## Proof depends on

- [Chase variants and their termination classes](../chase-termination/chase-variants-and-termination-classes.md)
- [Successful terminating chases yield universal models](../../dependencies-and-the-chase/successful-terminating-chases-yield-universal-models.md)
- [Tuple- and equality-generating dependencies and the chase](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)

## Sources

- A. Deutsch, A. Nash and J. Remmel, "The chase revisited", Proceedings of the 27th ACM SIGMOD-SIGACT-SIGART Symposium on Principles of Database Systems (PODS 2008), pp. 149–158, [doi:10.1145/1376916.1376938](https://doi.org/10.1145/1376916.1376938) (completeness of the core chase and undecidability of standard chase termination).
