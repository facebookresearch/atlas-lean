# Signed splitting of an anchored box

Let $d\ge2$ be an integer and $J=\prod_{i=1}^d[0,z_i)$ with $0\le z_i\le1$. For each $i$ choose an integer $n_i\ge0$ and a list $t_{i,0},\ldots,t_{i,n_i+1}$ in $[0,1]$, starting at $0$ and ending at $z_i$. The list need not be increasing. For $0\le j_i\le n_i$ set

$$
I_{i,j_i}=[\min(t_{i,j_i},t_{i,j_i+1}),\max(t_{i,j_i},t_{i,j_i+1})).
$$

For any real-valued finitely additive function $\nu$ on half-open boxes in $[0,1)^d$ with $\nu(\varnothing)=0$,

$$
\nu(J)=\sum_{j_1=0}^{n_1}\cdots\sum_{j_d=0}^{n_d}
\left(\prod_{i=1}^d\operatorname{sgn}(t_{i,j_i+1}-t_{i,j_i})\right)
\nu\!\left(\prod_{i=1}^d I_{i,j_i}\right),
$$

where $\operatorname{sgn}$ is the sign function, zero at zero.

## Sources

- H. Faure and C. Lemieux, [*Low-discrepancy sequences: Atanassov’s methods revisited*](https://www.math.uwaterloo.ca/~clemieux/papers/onlineVersionOct5.pdf), Math. Comput. Simulation 132 (2017), 236–256, in-press version, §2, Definition 1 and Lemma 2, p. 3.
