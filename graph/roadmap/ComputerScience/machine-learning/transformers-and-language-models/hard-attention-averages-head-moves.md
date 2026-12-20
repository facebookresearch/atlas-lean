# Hard attention computes scaled tape-head positions

Consider a run of a deterministic one-tape Turing machine through its first $i+1$ moves, for an integer $i\ge 0$. Let $c_j$ be the head position at time $j$ for $0\le j\le i+1$, starting at $c_0=0$, and let $m_j=c_{j+1}-c_j\in\{-1,1\}$ for $0\le j\le i$. Set $m_{-1}=0$ to record that there is no move before time zero. At time $i$, attend to the prefix with indices $0,\ldots,i$, using zero query and key vectors and taking the two active value coordinates at index $j$ to be $(m_j,m_{j-1})$, with all remaining value coordinates zero. Score each key by the negative absolute value of its dot product with the query, and average all values tied for maximum score. The output in the two active coordinates is $(c_{i+1}/(i+1),c_i/(i+1))$; every other output coordinate is zero.

## Depends on

- [Deterministic Turing machine with a right-infinite tape](deterministic-single-tape-turing-machine.md)

## Proof depends on

None.

## Sources

- Jorge Pérez, Pablo Barceló, and Javier Marinkovic, “Attention is Turing Complete,” Journal of Machine Learning Research 22 (2021), Section 4.2, Lemma 9 and equation (16), p. 16, and Appendix B, proof of Lemma 9, pp. 27–28. Published version: https://jmlr.csail.mit.edu/papers/volume22/20-302/20-302.pdf
