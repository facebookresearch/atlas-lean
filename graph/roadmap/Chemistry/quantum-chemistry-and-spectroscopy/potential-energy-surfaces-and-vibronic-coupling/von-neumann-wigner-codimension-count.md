# Von Neumann–Wigner codimension count for eigenvalue degeneracies

Real symmetric matrices with a repeated eigenvalue form a set of codimension $2$, and complex Hermitian ones a set of codimension $3$: a degeneracy imposes two real conditions in the real case and three in the complex case.

Let $\mathcal S_n$ be the real vector space of real symmetric $n\times n$ matrices ($n\ge2$, dimension $n(n+1)/2$) and $\mathcal H_n$ that of complex Hermitian ones (real dimension $n^2$). Let $\Sigma_{\mathbb R}\subset\mathcal S_n$ and $\Sigma_{\mathbb C}\subset\mathcal H_n$ be the matrices with a repeated eigenvalue.

1. $\Sigma_{\mathbb R}$ is closed and is a finite union of embedded smooth submanifolds of $\mathcal S_n$, the sets of matrices with a fixed list of eigenvalue multiplicities. The set of matrices with exactly one eigenvalue of multiplicity exactly $2$ and all other eigenvalues simple is open and dense in $\Sigma_{\mathbb R}$ and has codimension $2$ in $\mathcal S_n$. More generally, the matrices whose distinct eigenvalues have multiplicities $k_1,\dots,k_r$ form a submanifold of codimension $\sum_{i=1}^{r}\big(\tfrac{k_i(k_i+1)}2-1\big)$.
2. For $\Sigma_{\mathbb C}$ the same holds with codimension $3$ for one double eigenvalue and $\sum_{i=1}^{r}(k_i^2-1)$ in general.
3. For $n=2$: the real symmetric matrix with rows $(a,b)$, $(b,c)$ has a repeated eigenvalue if and only if $a=c$ and $b=0$, while the Hermitian matrix with rows $(a,b)$, $(\bar b,c)$, $a,c\in\mathbb R$, $b\in\mathbb C$, has one if and only if $a=c$, $\operatorname{Re}b=0$ and $\operatorname{Im}b=0$.

## Context

Graduate quantum chemistry and linear algebra. This is the count behind the [non-crossing theorem](von-neumann-wigner-non-crossing-theorem.md) and [Teller's conical intersections](teller-conical-intersection-normal-form.md): time-reversal-invariant (real) Hamiltonians need two parameters to reach a degeneracy, Hermitian ones three.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part 3: the eigenvalues of the $2\times2$ matrix are $\frac{a+c}2\pm\sqrt{\big(\frac{a-c}2\big)^2+|b|^2}$. Parts 1 and 2: the matrices with eigenvalue multiplicities $(k_1,\dots,k_r)$ are the orbits under conjugation by $O(n)$ (respectively $U(n)$) of the diagonal matrices with that multiplicity pattern, a bundle with fiber the $r$ distinct eigenvalues over $O(n)/(O(k_1)\times\cdots\times O(k_r))$, of dimension $r+\dim O(n)-\sum_i\dim O(k_i)$; subtracting from $\dim\mathcal S_n=\dim O(n)+n$ gives the codimension (with $U(k_i)$ and $k_i^2$ in the complex case). The double-eigenvalue stratum has the largest dimension among the strata of $\Sigma_{\mathbb R}$ and its closure contains the others. A good expansion adds pages for the orbit-type stratification of $\mathcal S_n$ and $\mathcal H_n$ under conjugation and for the dimensions of the homogeneous spaces $O(n)/(O(k_1)\times\cdots\times O(k_r))$ and $U(n)/(U(k_1)\times\cdots\times U(k_r))$.

## Sources

- J. von Neumann and E. P. Wigner, *Über das Verhalten von Eigenwerten bei adiabatischen Prozessen*, Physikalische Zeitschrift 30 (1929) 467–470; reprinted in *The Collected Works of Eugene Paul Wigner*, Springer, 1993, pp. 294–297, <https://doi.org/10.1007/978-3-662-02781-3_20>.
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in Mathematics 60, Springer, 1989, Appendix 10 (multiplicities of characteristic frequencies, and ellipsoids depending on parameters), <https://doi.org/10.1007/978-1-4757-2063-1>.
