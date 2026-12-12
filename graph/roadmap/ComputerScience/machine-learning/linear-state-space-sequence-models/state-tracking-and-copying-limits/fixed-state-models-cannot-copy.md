# Fixed-state sequence models cannot copy long strings

Any sequence model whose state takes at most $2^m$ values fails to copy random strings much longer than $m$ symbols, whereas a two-layer transformer copies strings exponentially longer than its n-gram window.

**Theorem (fixed-state models cannot copy).** Let $\mathcal{D}$ be an alphabet with $|\mathcal{D}| \ge 2$, and let the copy distribution draw $x \in \mathcal{D}^L$ uniformly and present the sequence $x$, a separator token and then ask for $x$ to be repeated token by token. A generalized state-space model is any sequence-to-sequence map that processes tokens one at a time through an update $s_t = u(s_{t-1}, x_t)$ on a finite state set $S$ and emits each output as a function of the current state. Then every such model with $|S| \le 2^m$ outputs the correct copy with probability at most

$$
\frac{2^m}{|\mathcal{D}|^{L}}
$$

over the copy distribution, so for fixed $m$ the success probability tends to zero exponentially in $L$. In contrast, for every $n$ there is a depth-two transformer of dimension $O(n \log |\mathcal{D}|)$, using hard-ALiBi positional bias, whose copying error on every copy distribution over lengths $2n \le L \le |\mathcal{D}|^n$ is at most the probability that some $n$-gram of the input repeats (in particular it is zero on distributions supported on strings without a repeated $n$-gram); for uniform inputs this is small whenever $L^2 \ll |\mathcal{D}|^n$.

## Expansion

The lower bound is a counting argument: after reading the input the model is in one of $2^m$ states, and its output after the separator is a deterministic function of that state, so it can be correct on at most $2^m$ of the $|\mathcal{D}|^L$ equally likely inputs. The upper bound implements an n-gram lookup: the first layer hashes each window of a few tokens, and the second layer attends to the previous occurrence of the current window and outputs the next token. Neither step uses time invariance or a convolutional form of the recurrence. Pages needed: generalized state-space models, the counting lemma, the hard-ALiBi attention mechanism, and the n-gram uniqueness bound for uniform strings.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Jelassi, D. Brandfonbrener, S. M. Kakade and E. Malach, *Repeat after me: transformers are better than state space models at copying*, Proceedings of the 41st International Conference on Machine Learning (ICML 2024), PMLR 235, 21502-21521, 2024; numbering of arXiv:2402.01032v2, Theorems 2.3 and 2.7. <https://arxiv.org/abs/2402.01032v2>
