# Adequacy of Iris weakest preconditions

Consider the [ML-like heap language](iris-heap-language.md) with fork. Let $e$ be an
expression, $\sigma$ any initial heap and $\varphi$ a first-order predicate on values:
its formulas contain no ownership, modalities or higher-order quantification.
Use the [basic-update weakest precondition](iris-basic-update-weakest-preconditions.md)
in the Iris base logic with the authoritative heap camera.

**Theorem.** Suppose the following judgment is derivable in that logic:

$$
\mathrm{True} \vdash \mathrm{wp}\ e\ \{\varphi\}.
$$

For every finite [thread-pool reduction](iris-thread-pool-reduction.md) from the
single main thread, including a run of zero steps,

$$
([e],\sigma) \to_{tp}^{\ast} ([e_1,\ldots,e_n],\sigma'), \qquad n \ge 1,
$$

both conclusions hold:

1. For each $1 \le i \le n$, either $e_i$ is a value or $\mathrm{red}(e_i,\sigma')$
   holds: the thread can take a step in the resulting heap.
2. If the main thread $e_1$ is a value $v$, then $\varphi(v)$ holds in the ordinary
   first-order interpretation.

## Depends on

- [Thread steps in the Iris heap language](iris-heap-language.md)
- [Thread-pool reduction in Iris](iris-thread-pool-reduction.md)
- [Basic-update weakest preconditions in Iris](iris-basic-update-weakest-preconditions.md)
- [Iris base logic](../../iris-base-logic/iris-base-logic.md)
- [Iris language interface and reducibility](../iris-weakest-preconditions.md)
- [Resource algebras](../../resource-algebras.md)

## Proof depends on

- [Finite-execution entailments for Iris weakest preconditions](iris-finite-execution-entailments.md)
- [Iris base logic](../../iris-base-logic/iris-base-logic.md)
- [Basic update modality](../../iris-base-logic/basic-update-modality.md)
- [Global ghost state and ghost ownership](../../iris-base-logic/global-ghost-state-and-ghost-ownership.md)
- [Authoritative camera](../../cameras/authoritative-camera.md)
- [Finite partial function camera](../../cameras/finite-partial-function-camera.md)
- [Exclusive camera](../../cameras/exclusive-camera.md)
- [Soundness of first-order interpretation](../../iris-base-logic/consistency-of-the-iris-base-logic.md)

## Sources

- R. Jung, R. Krebbers, J.-H. Jourdan, A. Bizjak, L. Birkedal and D. Dreyer, [*Iris from the ground up: a modular foundation for higher-order concurrent separation logic*](https://people.mpi-sws.org/~dreyer/papers/iris-ground-up/paper.pdf), *Journal of Functional Programming* 28, e20 (2018), §6.4, Theorem 6 and its proof (pp. 50–51); §5.8, Theorem 5 (p. 43, first-order interpretation), §6.1, Figure 12 (pp. 44–45) and §6.3.4 (p. 49, weakest precondition with fork).
