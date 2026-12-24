# Finite-execution entailments for Iris weakest preconditions

Let $e$ be an expression of the ML-like heap language, and let $\varphi$ be a first-order
predicate on its values, with no ownership, modalities or higher-order quantification.
Suppose a thread pool starting with $e$ alone takes exactly $k \ge 0$ steps between heaps
$\sigma$ and $\sigma'$:

$$
([e],\sigma) \to_{tp}^k ([e_1,\ldots,e_n],\sigma'), \qquad n \ge 1.
$$

Use the [basic-update weakest precondition](iris-basic-update-weakest-preconditions.md)
and its authoritative heap assertion $H$. Write $D(P) = U(\triangleright P)$ for a basic
update enclosing a later, and $D^j$ for $j$ iterations of $D$.

**Lemma.** In the Iris base logic, for each $1 \le i \le n$ one has

$$
H(\sigma) \ast \mathrm{wp}\ e\ \{\varphi\}
\vdash D^{k+1}\bigl(e_i \in \mathrm{Val} \vee \mathrm{red}(e_i,\sigma')\bigr),
$$

where $\mathrm{Val}$ is the set of values and $\mathrm{red}$ denotes the possibility of
a thread step. If the main thread $e_1$ is a value $v$, one also has

$$
H(\sigma) \ast \mathrm{wp}\ e\ \{\varphi\} \vdash D^{k+1}\bigl(\varphi(v)\bigr).
$$

## Depends on

- [Thread steps in the Iris heap language](iris-heap-language.md)
- [Thread-pool reduction in Iris](iris-thread-pool-reduction.md)
- [Basic-update weakest preconditions in Iris](iris-basic-update-weakest-preconditions.md)
- [Iris base logic](../../iris-base-logic/iris-base-logic.md)
- [Basic update modality](../../iris-base-logic/basic-update-modality.md)
- [Global ghost state and ghost ownership](../../iris-base-logic/global-ghost-state-and-ghost-ownership.md)
- [Authoritative camera](../../cameras/authoritative-camera.md)

## Proof depends on

- [Preservation of weakest preconditions across a thread pool](iris-pool-preservation.md)
- [Basic-update weakest preconditions in Iris](iris-basic-update-weakest-preconditions.md)
- [Guarded fixed points](../../iris-base-logic/guarded-fixed-points-of-uniform-predicates.md)
- [Iris base logic](../../iris-base-logic/iris-base-logic.md)
- [Basic update modality](../../iris-base-logic/basic-update-modality.md)

## Sources

- R. Jung, R. Krebbers, J.-H. Jourdan, A. Bizjak, L. Birkedal and D. Dreyer, [*Iris from the ground up: a modular foundation for higher-order concurrent separation logic*](https://people.mpi-sws.org/~dreyer/papers/iris-ground-up/paper.pdf), *Journal of Functional Programming* 28, e20 (2018), §6.4, proof of Theorem 6 (pp. 50–51, the two entailments at the top of p. 51), §5.8 (p. 43, first-order propositions and iteration of modalities) and §6.3.4 (p. 49, weakest precondition with fork).
