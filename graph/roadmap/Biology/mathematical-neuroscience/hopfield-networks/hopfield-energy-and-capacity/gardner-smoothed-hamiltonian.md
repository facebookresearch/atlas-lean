# Gaussian-smoothed Gardner Hamiltonian

Let $d,p\ge 1$ be integers, let $a^{(1)},\ldots,a^{(p)}\in\{-1,1\}^d$, and fix $\kappa\ge 0$, $\varepsilon>0$, $z>0$, and a field vector $b\in\mathbb R^d$. Write $H(x)=(2\pi)^{-1/2}\int_x^\infty e^{-t^2/2}\,dt$ for the standard Gaussian upper tail. For a subset $A\subseteq\{1,\ldots,p\}$, define the smoothed Hamiltonian on $\mathbb R^d$ by

$$
\mathcal H_A(w)=-\sum_{\nu\in A}\log H\!\left(\frac{\kappa-d^{-1/2}a^{(\nu)}\cdot w}{\sqrt\varepsilon}\right)+b\cdot w+\frac z2\|w\|_2^2,
$$

where the dot product and norm are Euclidean, $\log$ is natural, and an empty sum is zero.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Shcherbina and B. Tirozzi, "Rigorous Solution of the Gardner Problem", Communications in Mathematical Physics 234 (2003), 383–422, doi:10.1007/s00220-002-0783-3; arXiv:math-ph/0112003v1, §2, equations (2.10)–(2.11), and §3, proof of Theorem 2, omitted-pattern partition function defined after equation (3.26).
