# Two-sided Fourier–Laplace expansion at an odd-order saddle

Let $U\subseteq\mathbb C$ be an open neighbourhood of $0$ and let $A,\phi$ be holomorphic on $U$ with Taylor coefficients $b_j$ and $c_j$ at $0$. Let $k\ge3$ be **odd** and $\ell\ge0$ be integers with $c_j=0$ for $j<k$, $c_k\ne0$, $b_j=0$ for $j<\ell$ and $b_\ell\ne0$. Let $\varepsilon>0$ and let $\gamma:[-\varepsilon,\varepsilon]\to U$ be infinitely differentiable with $\gamma(0)=0$, $v=\gamma'(0)\ne0$, and $\operatorname{Re}\phi(\gamma(t))>0$ for every $t\ne0$.

Then $c_kv^k$ is a nonzero purely imaginary number. Let $\sigma\in\{1,-1\}$ be the sign of its imaginary part (so the curve $\phi(\gamma(t))$, $t\ge0$, leaves $0$ in the direction $\sigma i$), and put

$$\zeta=-e^{i\sigma\pi/k},$$

a $k$-th root of unity. Let $\eta=\rho/v$, where $\rho$ is the principal $k$-th root of $c_kv^k$, let $a_j$ be the coefficients of the one-sided expansion along $t\mapsto\gamma(t)$, $0\le t\le\varepsilon$ (as on [One-sided Fourier–Laplace expansion at an analytic finite-order saddle](one-sided-analytic-fourier-laplace-expansion.md)), and $C(k,j)=\Gamma\big((1+j)/k\big)/k$. For every integer $M>\ell$, as $\lambda\to+\infty$,

$$\int_\gamma A(z)\,e^{-\lambda\phi(z)}\,dz=\sum_{j=\ell}^{M-1}\big(1-\zeta^{\,j+1}\big)\,a_j\,C(k,j)\,\big(\eta\,\lambda^{1/k}\big)^{-(1+j)}+O\!\left(\lambda^{-(1+M)/k}\right).$$

## Depends on

- [One-sided Fourier–Laplace expansion at an analytic finite-order saddle](one-sided-analytic-fourier-laplace-expansion.md)

## Proof depends on

- [One-sided Fourier–Laplace expansion at an analytic finite-order saddle](one-sided-analytic-fourier-laplace-expansion.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, Ch. 4, Theorem 4.1, (4.2) and part (iii), odd case, printed p. 106; §4.2, Step 2, the relation between the two half-contours and the odd case, where the sign is read from the tangent direction of the image of the forward half-curve, printed pp. 116–118. [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf).
