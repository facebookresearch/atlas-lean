# Two-sided Fourier–Laplace expansion at an even-order saddle

Let $U\subseteq\mathbb C$ be an open neighbourhood of $0$ and let $A,\phi$ be holomorphic on $U$ with Taylor coefficients $b_j$ and $c_j$ at $0$. Let $k\ge2$ be **even** and $\ell\ge0$ be integers with $c_j=0$ for $j<k$, $c_k\ne0$, $b_j=0$ for $j<\ell$ and $b_\ell\ne0$. Let $\varepsilon>0$ and let $\gamma:[-\varepsilon,\varepsilon]\to U$ be infinitely differentiable with $\gamma(0)=0$, $v=\gamma'(0)\ne0$, and $\operatorname{Re}\phi(\gamma(t))>0$ for every $t\ne0$.

Let $\eta=\rho/v$, where $\rho$ is the principal $k$-th root of $c_kv^k$, let $a_j$ be the coefficients of the one-sided expansion along $t\mapsto\gamma(t)$, $0\le t\le\varepsilon$ (as on [One-sided Fourier–Laplace expansion at an analytic finite-order saddle](one-sided-analytic-fourier-laplace-expansion.md)), and $C(k,j)=\Gamma\big((1+j)/k\big)/k$. For every integer $M>\ell$, as $\lambda\to+\infty$,

$$\int_\gamma A(z)\,e^{-\lambda\phi(z)}\,dz=\sum_{\substack{\ell\le j\le M-1\\ j\ \text{even}}}2\,a_j\,C(k,j)\,\big(\eta\,\lambda^{1/k}\big)^{-(1+j)}+O\!\left(\lambda^{-(1+M)/k}\right).$$

So the terms with odd $j$ vanish. Reversing the orientation of $\gamma$ changes $\eta$ to $-\eta$ and the integral to its negative.

## Depends on

- [One-sided Fourier–Laplace expansion at an analytic finite-order saddle](one-sided-analytic-fourier-laplace-expansion.md)

## Proof depends on

- [One-sided Fourier–Laplace expansion at an analytic finite-order saddle](one-sided-analytic-fourier-laplace-expansion.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, Ch. 4, Theorem 4.1, (4.2) and part (iii), even case, printed p. 106; §4.2, Step 2, the relation between the two half-contours and the even case, printed pp. 116–117. [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf).
