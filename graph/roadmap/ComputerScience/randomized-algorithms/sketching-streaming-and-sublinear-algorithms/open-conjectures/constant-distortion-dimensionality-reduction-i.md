# Constant-Distortion Dimensionality Reduction in l_1

For a fixed distortion $D>1$, how fast must the least dimension $k_1(n,D)$ grow so that every $n$-point subset of $\ell_1$ embeds into $\ell_1^{k_1(n,D)}$ with distortion at most $D$? The known bounds place the growth exponent between order $1/D^2$ and $1$, and its exact value is unknown.

For $k\ge1$ let $\ell_1^k$ be $\mathbb{R}^k$ with the norm $\lVert z\rVert_1=\sum_{i=1}^{k}|z_i|$, and let $\ell_1$ be the space of absolutely summable real sequences. A map $f:X\to\ell_1^k$ on a finite set $X\subseteq\ell_1$ has distortion at most $D\ge1$ if there is $r>0$ with

$$
r\,\lVert x-y\rVert_1\le\lVert f(x)-f(y)\rVert_1\le D\,r\,\lVert x-y\rVert_1\qquad\text{for all }x,y\in X.
$$

For integers $n\ge2$ and real $D>1$ let $k_1(n,D)$ be the least $k$ such that every $n$-point subset of $\ell_1$ admits such a map into $\ell_1^k$. Put

$$
\alpha(D)=\limsup_{n\to\infty}\frac{\log k_1(n,D)}{\log n}\in[0,1].
$$

The question: determine $\alpha(D)$ for each fixed $D>1$. In particular, is $\alpha(D)<1$ for some $D$, that is, is there $\delta>0$ with $k_1(n,D)=O(n^{1-\delta})$? This asks for polynomially sublinear dimension $n^{1-\Omega(1)}$, which is stronger than $k_1(n,D)=o(n)$. Further, does $\alpha(D)$ decay like $1/D^2$, like $1/D$, or otherwise as $D\to\infty$? The question whether dimension $(\log n)^{O(1)}$, or more generally $n^{o(1)}$, suffices for some constant $D$ is not part of it: Brinkman and Charikar (Journal of the ACM, 2005) answered it negatively, since their bound gives $\alpha(D)>0$ for every $D$. The question whether dimension $(\log n)^{O(1)}$, or more generally $n^{o(1)}$, suffices for some constant $D$ is not part of it: Brinkman and Charikar (Journal of the ACM, 2005) answered it negatively, since their bound gives $\alpha(D)>0$ for every $D$.

## What would settle it

Matching upper and lower bounds on $k_1(n,D)$ up to factors $n^{o(1)}$, for every fixed $D$, would determine $\alpha(D)$. Partial progress would be an embedding into $n^{1-\delta}$ dimensions with some constant distortion, or a lower bound $n^{1-o(1)}$ for some fixed $D$ larger than $1$ plus an arbitrarily small amount.

## Status

As of 2026-12-12, Linial's question on the least dimension $k(n,\gamma)$ appears in the problem collection edited by Matoušek, which marks its logarithmic-dimension part as answered by Brinkman and Charikar; this page asks for the remaining growth rate and does not certify its present status. Brinkman and Charikar prove $k_1(n,D)\ge n^{\Omega(1/D^2)}$ (simpler proofs by Lee and Naor, and by Regev), so $\alpha(D)\ge c/D^2$ and no polylogarithmic dimension is possible for constant distortion. For distortion $1+\varepsilon$, Newman and Rabinovich give $k_1(n,1+\varepsilon)\le c(\varepsilon)\,n$, so $\alpha(D)\le1$, and Andoni, Charikar, Neiman and Nguyen prove the lower bound $n^{1-O(1/\log(1/\varepsilon))}$. In contrast, Euclidean dimension reduction needs only $O(\varepsilon^{-2}\log n)$ dimensions ([Johnson–Lindenstrauss](../johnson-lindenstrauss-optimality-and-metric-embeddings/johnson-lindenstrauss-lemma-for-finite-point-sets.md)).

## Depends on

- [Distortion of a metric embedding and the Euclidean dimension-reduction function](../johnson-lindenstrauss-optimality-and-metric-embeddings/bi-lipschitz-distortion-of-metric-embeddings.md)

## Proof depends on

None.

## Sources

- B. Brinkman and M. Charikar, "On the impossibility of dimension reduction in $\ell_1$", Journal of the ACM 52(5) (2005), [https://doi.org/10.1145/1089023.1089026](https://doi.org/10.1145/1089023.1089026).
- J. Matoušek (editor), "Open problems on embeddings of finite metric spaces", problem collection, problem "Dimension reduction in $\ell_1$ (Nathan Linial)", [https://web.math.princeton.edu/~naor/homepage%20files/metrop.pdf](https://web.math.princeton.edu/~naor/homepage%20files/metrop.pdf).
- A. Andoni, M. Charikar, O. Neiman and H. L. Nguyen, "Near linear lower bound for dimension reduction in $\ell_1$", Proceedings of the 52nd IEEE Symposium on Foundations of Computer Science (FOCS 2011).
- J. R. Lee and A. Naor, "Embedding the diamond graph in $L_p$ and dimension reduction in $L_1$", Geometric and Functional Analysis 14 (2004).
