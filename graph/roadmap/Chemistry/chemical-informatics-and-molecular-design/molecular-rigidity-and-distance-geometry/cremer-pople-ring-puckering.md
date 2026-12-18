# Cremer-Pople Ring-Puckering Coordinate Theorem

The out-of-plane displacements of an $N$-membered ring from its mean plane decompose uniquely into $N-3$ Fourier puckering coordinates whose squares sum to the total squared displacement; for six-membered rings they form spherical coordinates $(Q,\theta,\phi)$.

Let $N\ge 4$ and let $R_1,\dots,R_N\in\mathbb{R}^3$ be the ring atom positions with centroid at the origin, $\sum_jR_j=0$. Put

$$
R'=\sum_{j=1}^{N}R_j\sin\frac{2\pi(j-1)}{N},\qquad R''=\sum_{j=1}^{N}R_j\cos\frac{2\pi(j-1)}{N},
$$

assume $R'\times R''\neq 0$, let $n=R'\times R''/\|R'\times R''\|$ be the mean-plane normal, and let $z_j=R_j\cdot n$. For $2\le m\le\lfloor(N-1)/2\rfloor$ define $q_m\ge 0$ and $\phi_m$ by

$$
q_m\cos\phi_m=\sqrt{\frac2N}\sum_{j=1}^{N}z_j\cos\frac{2\pi m(j-1)}{N},\qquad q_m\sin\phi_m=-\sqrt{\frac2N}\sum_{j=1}^{N}z_j\sin\frac{2\pi m(j-1)}{N},
$$

and, for even $N$, $q_{N/2}=N^{-1/2}\sum_{j=1}^{N}(-1)^{j-1}z_j$.

**Theorem.** (1) $\sum_jz_j=\sum_jz_j\cos\frac{2\pi(j-1)}{N}=\sum_jz_j\sin\frac{2\pi(j-1)}{N}=0$, so $z$ lies in the $(N-3)$-dimensional subspace $W\subseteq\mathbb{R}^N$ cut out by these three conditions.

(2) The map sending $z$ to the vector of the pairs $(q_m\cos\phi_m,q_m\sin\phi_m)$, $2\le m\le\lfloor(N-1)/2\rfloor$, followed for even $N$ by $q_{N/2}$, is a linear isometry of $W$ onto $\mathbb{R}^{N-3}$. Equivalently, every $z\in W$ is uniquely written as

$$
z_j=\sqrt{\frac2N}\sum_{m=2}^{\lfloor(N-1)/2\rfloor}q_m\cos\Bigl(\phi_m+\frac{2\pi m(j-1)}{N}\Bigr)+\frac{q_{N/2}}{\sqrt N}(-1)^{j-1},
$$

where the last term is present only for even $N$, and the total puckering amplitude $Q\ge 0$ satisfies $Q^2=\sum_jz_j^2=\sum_mq_m^2+q_{N/2}^2$. Each phase $\phi_m$ is determined modulo $2\pi$ when $q_m>0$.

(3) For $N=6$, writing $q_2=Q\sin\theta$, $q_3=Q\cos\theta$ and $\phi=\phi_2$ with $Q\ge 0$, $0\le\theta\le\pi$ and $0\le\phi<2\pi$ gives spherical coordinates on $W\cong\mathbb{R}^3$.

## Context

Cremer-Pople coordinates give a canonical, conformation-independent description of ring puckering, used to classify chair, boat and twist forms of cyclohexanes and the pseudorotation of furanose rings in nucleic acids.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part 1 follows from $\sum_jz_j=n\cdot\sum_jR_j=0$ and $\sum_jz_j\sin\frac{2\pi(j-1)}{N}=n\cdot R'=0$, similarly with $R''$, because $n$ is orthogonal to both. Part 2 is the real discrete Fourier theorem: the vectors $\cos\frac{2\pi m(j-1)}{N}$ and $\sin\frac{2\pi m(j-1)}{N}$ for $1\le m<N/2$, the constant vector, and for even $N$ the alternating vector form an orthogonal basis of $\mathbb{R}^N$ with squared norms $N/2$, $N/2$, $N$ and $N$; removing the constant and $m=1$ vectors leaves an orthogonal basis of $W$, and the normalizations make the coefficient map an isometry, which gives Parseval's identity. Part 3 is the polar decomposition of $(q_2\cos\phi_2,q_2\sin\phi_2,q_3)$ with $q_2\ge 0$. Needed sub-lemmas: orthogonality relations for discrete trigonometric sums, the dimension count $N-3$ for both parities, and uniqueness of polar and spherical coordinates away from the axis.

## Sources

- [D. Cremer, J. A. Pople, General definition of ring puckering coordinates, Journal of the American Chemical Society 97 (1975) 1354-1358](https://doi.org/10.1021/ja00839a011)
