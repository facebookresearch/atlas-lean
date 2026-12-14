# Expansion of the rescaled Cauchy kernel

Define polynomials $q_k(t)$, $k\ge0$, by the identity of formal power series in $v$ with polynomial coefficients in $t$

$$
\exp\Bigl(\sum_{j\ge1}(-1)^j\Bigl(\frac{t^j}{j}-\frac{t^{j+1}}{j+1}\Bigr)v^j\Bigr)=\sum_{k\ge0}q_k(t)\,v^k ,
$$

the expansion at $v=0$ of $e^t(1+vt)^{-1-1/v}$. Thus $q_0=1$, $q_1(t)=(t^2-2t)/2$ and $q_2(t)=(3t^4-20t^3+24t^2)/24$. For every integer $K\ge0$ there is a constant $C_K$ such that, for every sufficiently large integer $n$ and every complex $t$ with $|t|\le1+(\log n)^2$,

$$
\Bigl|\Bigl(1+\frac tn\Bigr)^{-n-1}-e^{-t}\sum_{k=0}^{K}\frac{q_k(t)}{n^k}\Bigr|\le C_K\,\bigl|e^{-t}\bigr|\,(1+|t|)^{2K+2}\,n^{-K-1}.
$$

Here $\log n$ is the real logarithm, and $(1+t/n)^{-n-1}$ is an integer power.

## Proof outline

For $|t|<n$, $(1+t/n)^{-n-1}=e^{-t}\exp(E_n(t))$ with $E_n(t)=t-(n+1)\operatorname{Log}(1+t/n)$, and expanding the logarithm gives $E_n(t)=\sum_{j\ge1}(-1)^j\bigl(t^j/j-t^{j+1}/(j+1)\bigr)n^{-j}$, the exponent above at $v=1/n$. For $|t|\le1+(\log n)^2$ and $n$ large, $|t|/n\le1/2$ and $|t|^2/n\le1$. The tail of this series after its $K$th term is then at most a constant times $(1+|t|)^{K+2}n^{-K-1}$, and $|E_n(t)|$ stays bounded. Expanding $\exp(E_n(t))$ and collecting powers of $1/n$, every product of terms of total order $m$ in $1/n$ is a polynomial in $t$ of degree at most $2m$, so the terms of order greater than $K$ contribute at most a constant times $(1+|t|)^{2K+2}n^{-K-1}$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009. The explicit bound $C_K|e^{-t}|(1+|t|)^{2K+2}n^{-K-1}$ on $|t|\le1+(\log n)^2$ is derived here; it makes explicit the uniform error terms of step (iii). The expansion, its first terms, and its terminating form with uniform error terms where $\operatorname{Re}t\le\log^2n$ on the Hankel contour: [§VI.2, proof of Theorem VI.1, Eq. (19), p. 382, and step (iii), p. 383](https://ac.cs.princeton.edu/home/AC.pdf). The generating function: [Note VI.3, p. 384](https://ac.cs.princeton.edu/home/AC.pdf).
