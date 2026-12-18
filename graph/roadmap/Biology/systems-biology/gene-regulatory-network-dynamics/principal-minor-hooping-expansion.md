# Hooping expansion of a principal minor

Let $A=(a_{ij})$ be a real $n\times n$ matrix with $n\ge 1$, and let $I\subseteq\{1,\ldots,n\}$. Write $A_I$ for the submatrix formed by retaining exactly the rows and columns indexed by $I$, in increasing order. Then

$$
\det(A_I)=(-1)^{|I|+1}\sum_H\operatorname{sgn}(H)\prod_{(j\to i)\in E(H)}|a_{ij}|,
$$

where $|I|$ is the number of elements of $I$ and the sum ranges over all hoopings $H$ in $G(A)$ with support $I$. A sum over no hoopings is $0$. For $I=\varnothing$ there is one empty hooping, its edge product is $1$, and the empty principal minor is $1$.

## Depends on

- [Signed hooping of a matrix](signed-matrix-hooping.md)

## Proof depends on

- [Hooping sign of a nonzero determinant term](hooping-sign-of-determinant-term.md)

## Sources

- C. Soulé, Graphic requirements for multistationarity, ComPlexUs 1 (2003), 123–133, arXiv:q-bio/0403033v1, Section 1.4, proof of Lemma 2, equation (8), rewritten using the determinant sign factor in that proof.
