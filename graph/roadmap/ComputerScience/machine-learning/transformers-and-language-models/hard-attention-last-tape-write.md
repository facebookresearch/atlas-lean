# Hard attention retrieves the last write to the next tape cell

Consider the first $i+1$ moves of a deterministic one-tape Turing machine, where $i\ge 0$. Write $c_j$ for the head position at time $j$ for $0\le j\le i+1$, with $c_0=0$, and $w_j$ for the symbol written at time $j$ for $0\le j\le i$. For each $0\le j\le i$, let $\epsilon_j=1/(j+1)$. Take the query and keys, in their three active coordinates, to be

$$
q=(\epsilon_i c_{i+1},\epsilon_i,\epsilon_i^2/3),\qquad k_j=(\epsilon_j,-\epsilon_j c_j,\epsilon_j^2).
$$

Fix a numbering of the tape alphabet $\Sigma$ by $1,\ldots,|\Sigma|$, and let $e(w)$ be the vector with a $1$ at the coordinate numbered by $w$ and zeros elsewhere. Take $v_j=(e(w_j),j)$. Pad the query, keys, and values on the right with zeros to a common dimension at least $\max(3,|\Sigma|+1)$. With scores $-|\langle q,k_j\rangle|$ given by the negative absolute dot products, hard attention averages the values at the maximizing indices. There is a unique maximizing index: it is the largest $j\in\{0,\ldots,i\}$ with $c_j=c_{i+1}$ if one exists, and $i$ otherwise. Thus the output gives the symbol and time of the latest write at $c_{i+1}$ when that cell has been visited, and returns $v_i$ as a fallback when it has not.

## Depends on

- [Deterministic Turing machine with a right-infinite tape](deterministic-single-tape-turing-machine.md)

## Proof depends on

None.

## Sources

- Jorge Pérez, Pablo Barceló, and Javier Marinkovic, “Attention is Turing Complete,” Journal of Machine Learning Research 22 (2021), Section 4.2, Lemma 10, p. 17, and Appendix B, proof of Lemma 10, pp. 28–31. Published version: https://jmlr.csail.mit.edu/papers/volume22/20-302/20-302.pdf
