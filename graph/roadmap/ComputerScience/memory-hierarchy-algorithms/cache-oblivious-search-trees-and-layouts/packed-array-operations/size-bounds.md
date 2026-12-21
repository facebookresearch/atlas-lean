# Size bounds for packed memory arrays

Let $(A_i)_{i\in I}$ be a family of arrays as in [Packed memory arrays](../packed-memory-array.md), all over the same linearly ordered type. Write $N_i$ for the number of stored elements and $P_i=s_i 2^{h_i}$ for the number of slots, with $2^{h_i}$ segments of $s_i$ slots each, where $s_i,h_i$ are natural numbers.

The family has $\Theta(N)$ slots and $\Theta(\log N)$ slots per segment if and only if, as $N_i\to\infty$,

$$
P_i=\Theta(N_i) \qquad\text{and}\qquad s_i=\Theta(\log N_i).
$$

That is, there are positive real constants $C,D$ and a natural number $N_0\ge 2$ such that for every $i$ with $N_i\ge N_0$,

$$
P_i\le C N_i,\qquad N_i\le D P_i,\qquad s_i\le C\log N_i,\qquad \log N_i\le D s_i.
$$

Here $\log$ is natural. If the element counts are bounded, including when $I$ is empty, the condition is vacuous for a sufficiently large cutoff.

## Sources

- Michael A. Bender, Erik D. Demaine and Martín Farach-Colton, [*Cache-Oblivious B-Trees*](https://erikdemaine.org/papers/CacheObliviousBTrees_SICOMP/paper.pdf), SIAM Journal on Computing 35(2) (2005), §2.3, p. 8 of the authors' copy. The paper takes $P=cN$ for fixed $c>1$ and segment lengths of order $\log P$. The two asymptotic comparisons for an indexed family are the convention here.
