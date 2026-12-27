# Thread-pool reduction in Iris

Fix an [Iris language](../iris-weakest-preconditions.md).
A per-thread step $(e,\sigma) \to_t (e',\sigma',F)$ changes the expression $e$ to
$e'$, changes the shared state $\sigma$ to $\sigma'$ and produces a list $F$ of
new threads. Only non-values can step.

A thread pool is a list of expressions. Write $;$ for concatenation and $[e]$ for
a singleton. The *thread-pool reduction* $\to_{tp}$ consists exactly of the steps

$$
(T_1;[e];T_2,\sigma) \to_{tp} (T_1;[e'];T_2;F,\sigma')
\qquad\text{for } (e,\sigma) \to_t (e',\sigma',F).
$$

The lists $T_1$, $T_2$ and $F$ may be empty. The chosen thread keeps its position;
the new threads enter at the end in list order. Write $\to_{tp}^k$ for exactly
$k$ steps, $k \in \mathbb{N}$, and $\to_{tp}^\ast$ for any finite number of steps,
including zero.

## Depends on

- [Iris language interface and per-thread steps](../iris-weakest-preconditions.md)

## Proof depends on

None.

## Sources

- R. Jung, R. Krebbers, J.-H. Jourdan, A. Bizjak, L. Birkedal and D. Dreyer, [*Iris from the ground up: a modular foundation for higher-order concurrent separation logic*](https://people.mpi-sws.org/~dreyer/papers/iris-ground-up/paper.pdf), *Journal of Functional Programming* 28, e20 (2018), §6.1, Figure 12 (pp. 44–45, pool rule), §6.4 (pp. 50–51, finite reductions), §7.3 (p. 59, abstract language interface) and §7.4, Theorem 7 (p. 61, pool reduction for that interface).
