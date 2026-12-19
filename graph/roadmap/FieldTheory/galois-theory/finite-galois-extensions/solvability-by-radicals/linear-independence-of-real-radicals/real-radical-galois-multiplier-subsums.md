# Galois multiplier subsums vanish in a real radical relation

**Lemma for a Galois overfield.** Let $K$ be a subfield of $\mathbb R$ and let $M\subseteq\mathbb C$ be a finite Galois extension of $K$ containing a primitive $n$-th root of unity $\zeta$, with $n\ge 2$. Let $b_1,\ldots,b_s$ be distinct nonzero real elements of $M$ with $b_i^n\in K$ for every $i$. Suppose $c_1,\ldots,c_s\in K$ satisfy $\sum_{i=1}^s c_i b_i=0$. Fix a $K$-automorphism $\sigma$ of $M$. For each integer $t$ with $0\le t<n$, set

$$C_t=\sum_{\substack{1\le i\le s\\ \sigma(b_i)=b_i\zeta^t}}c_i b_i.$$

Then $C_t=0$ for every $t$.

## Depends on

- [Four equivalent characterizations of finite Galois extensions](../../galois-extension-characterization.md) supplies the finite Galois setting for the automorphisms.

## Proof depends on

The generalization to any such relation in a finite Galois overfield is derived here. The argument uses only the given powers in the base field, not minimality of the exponents or of the relation.

- [An affine map and negation reach every residue](affine-map-and-negation-orbit.md). Write $\sigma(\zeta)=\zeta^d$ with $d$ coprime to $n$. Applying $\sigma$ to a relation of the form below replaces $k$ by $1+dk$, since $\sigma(C_t)=\zeta^t C_t$. Complex conjugation replaces $k$ by $-k$, since each $C_t$ is real. The initial relation is the case $k=0$, so the orbit lemma gives the equation for every residue $k$ modulo $n$:

    $$\sum_{t=0}^{n-1}C_t(\zeta^t)^k=0.$$

- [Fourier matrix times its inverse is the identity](../../../../../LinearAlgebra/special-matrices/circulant-matrices/the-fourier-matrix/fourier-matrix-mul-inv.md). The coefficient matrix has entries $(\zeta^t)^k$ with $0\le k,t<n$. Its invertibility forces all the subsums to vanish.

## Sources

- Richard Carr and Cormac O’Sullivan, [*On the linear independence of roots*](https://doi.org/10.1142/S1793042109002018), *Int. J. Number Theory* **5** (2009), no. 1, 161–171. [arXiv:math/0703522v2](https://arxiv.org/pdf/math/0703522v2), §2, pp. 3–4, proof of Theorem 1.1, the grouping by multiplier and equations (7)–(8) for the minimal dependent family in its splitting field.
