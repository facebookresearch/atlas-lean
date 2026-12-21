# Hard attention retrieves the input symbol at a clamped position

Let $\Sigma$ be a finite nonempty alphabet, $n\ge 1$, and $s_1,\ldots,s_n\in\Sigma$. Fix a numbering of $\Sigma$ by $1,\ldots,|\Sigma|$ and let $e(s)$ be the vector with a $1$ at the coordinate numbered by $s$ and zeros elsewhere. Use rational vectors with consecutive blocks of lengths $b,|\Sigma|,1,|\Sigma|,1,4$, where $b$ is a positive integer. For each $1\le i\le n$, take the key $k_i$ to be zero outside its final block $(i,-1,0,0)$ and take the value $v_i=(0,e(s_i),i,0,0,0)$, where each zero denotes a zero block of the required length. Let $q$ be any query whose final block is $(1,j,u,v)$ for a positive integer $j$ and rationals $u,v$. Score index $i$ by $-|\langle q,k_i\rangle|$, where the brackets denote the dot product, and define hard attention as the arithmetic mean of the values at all indices with maximum score. Its output is $v_{\min(j,n)}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Jorge Pérez, Pablo Barceló, and Javier Marinkovic, “Attention is Turing Complete,” Journal of Machine Learning Research 22 (2021), Section 4.2, Lemma 7, p. 15, and Appendix B, proof of Lemma 7, pp. 24–25. Published version: https://jmlr.csail.mit.edu/papers/volume22/20-302/20-302.pdf
