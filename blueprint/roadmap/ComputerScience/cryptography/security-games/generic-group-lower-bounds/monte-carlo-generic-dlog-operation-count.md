# Bounded-error randomized generic discrete logarithms: a call lower bound

The resource is a worst-case bound on oracle calls; success is averaged over the secret, encoding and independent coins. Random external group samples are **not** included in the oracle interface.

Let $p$ be prime, $G=\langle g\rangle$ cyclic of known order $p$, and $\ell$ any word length with $p\le2^\ell$. Label the group by a uniform injection $\sigma:G\to\{0,1\}^{\ell}$ and draw $x$ uniformly modulo $p$, independently. The inputs are $\sigma(g),\sigma(xg)$. An algorithm may inspect visible bits and compare them, but obtains group results only by calls for identity, inverse or composition on previously obtained handles (identity takes none). Each call costs one; local computation is free. There is no free random-element oracle.

For every nonnegative integer $q$ and every randomized strategy making at most $q$ calls on every path, if it outputs $x$ with probability **strictly greater than $1/2$** over $x,\sigma$ and its independent private coins, then

$$
q>\sqrt p-4\lceil\log_2 p\rceil.
$$

Write $c=1$. For any $\eta>0$ there is $p_0$ such that, for every prime $p\ge p_0$, all eligible word lengths and strategies above satisfy $q\ge(c-\eta)\sqrt p$. This is a lower bound, not an expected running time or an upper bound. A negative right-hand side in the finite inequality yields no nontrivial bound.

## Depends on

- [Strategy with a fixed call budget](../generic-group-model-with-deeply-embedded-program/generic-group-experiments-with-random-bit-string/strategy.md)
- [Random-identifier experiment](../generic-group-model-with-deeply-embedded-program/generic-group-experiments-with-random-bit-string/experiment.md)

## Proof depends on

- [Strategy with a fixed call budget](../generic-group-model-with-deeply-embedded-program/generic-group-experiments-with-random-bit-string/strategy.md)
- [Random-identifier experiment](../generic-group-model-with-deeply-embedded-program/generic-group-experiments-with-random-bit-string/experiment.md)
- [Shoup’s random-identifier lower bound](../../public-key/hardness-assumptions/shoup-s-generic-lower-bound-for-discrete.md)

## Sources

- [Sutherland, MIT 18.783, Spring 2013, Lecture 11, §11.1](https://math.mit.edu/classes/18.783/2013/LectureNotes11.pdf), Theorem 11.1 and Corollary 11.3, here without a random-element oracle. The finite threshold uses the two-input experiment of Theorem 11.1. The asymptotic lower bound in Corollary 11.3 also allows a restricted number of random-element samples.
