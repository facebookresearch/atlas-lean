# Preservation of weakest preconditions across a thread pool

Let $\varphi$ be a first-order predicate on values of the ML-like heap language,
without ownership, modalities or higher-order quantification. For a nonempty list
$T=[e_1,\ldots,e_n]$ of threads and a heap $\sigma$, write

$$
A_\varphi(T,\sigma) = H(\sigma) \ast \mathrm{wp}\ e_1\ \{\varphi\}
  \ast \mathop{\ast}_{2 \le i \le n} \mathrm{wp}\ e_i\ \{v.\,\mathrm{True}\}.
$$

Here $H$ denotes the authoritative heap assertion and $\mathrm{wp}$ the
[basic-update weakest precondition](iris-basic-update-weakest-preconditions.md).
The separating conjunction over the remaining threads is $\mathrm{True}$ when $n=1$. Write
$D(P)=U(\triangleright P)$ for a basic update enclosing a later, and $D^k$ for
$k$ iterations, with $D^0(P)=P$.

**Lemma.** For any two nonempty thread pools $T,T'$ and heaps $\sigma,\sigma'$,
if $(T,\sigma) \to_{tp}^k (T',\sigma')$ in exactly $k \ge 0$ steps, the Iris base
logic derives

$$
A_\varphi(T,\sigma) \vdash D^k\bigl(A_\varphi(T',\sigma')\bigr).
$$

## Depends on

- [Thread steps in the Iris heap language](iris-heap-language.md)
- [Thread-pool reduction in Iris](iris-thread-pool-reduction.md)
- [Basic-update weakest preconditions in Iris](iris-basic-update-weakest-preconditions.md)
- [Iris base logic](../../iris-base-logic/iris-base-logic.md)
- [Basic update modality](../../iris-base-logic/basic-update-modality.md)

## Proof depends on

- [Thread-pool reduction in Iris](iris-thread-pool-reduction.md)
- [Basic-update weakest preconditions in Iris](iris-basic-update-weakest-preconditions.md)
- [Guarded fixed points](../../iris-base-logic/guarded-fixed-points-of-uniform-predicates.md)
- [Iris base logic](../../iris-base-logic/iris-base-logic.md)
- [Basic update modality](../../iris-base-logic/basic-update-modality.md)

## Sources

- R. Jung, R. Krebbers, J.-H. Jourdan, A. Bizjak, L. Birkedal and D. Dreyer, [*Iris from the ground up: a modular foundation for higher-order concurrent separation logic*](https://people.mpi-sws.org/~dreyer/papers/iris-ground-up/paper.pdf), *Journal of Functional Programming* 28, e20 (2018), §6.4, proof of Theorem 6 (p. 50, displayed preservation rule); Figure 11 (p. 36, unit of separating conjunction), §5.8 (p. 43, iteration of modalities), Figure 12 (p. 45) and §6.3.4 (p. 49).
