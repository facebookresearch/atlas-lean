# Continuous spectrum and eigenvalue equation of the first Kuramoto mode

Let $K>0$ and let $g$ be an even, continuous probability density on $\mathbb R$, strictly decreasing on $[0,\infty)$. On $H=L^2(g\,d\omega)$ the first-mode operator $T_1=iM+(K/2)P$ has continuous spectrum $i\operatorname{supp}(g)=i\mathbb R$ and empty residual spectrum. Here continuous spectrum means that $\lambda I-T_1$ is injective with dense range but is not onto.

Its eigenvalues are precisely the $\lambda$ with $\operatorname{Re}\lambda>0$ satisfying

$$
D(\lambda)=\int_{\mathbb R}\frac{g(\omega)}{\lambda-i\omega}\,d\omega=\frac{2}{K}.
$$

For each such root the eigenspace is spanned by $q_\lambda(\omega)=1/(\lambda-i\omega)$.

## Depends on

- [Linear operators for Kuramoto phase modes](kuramoto-mode-operators.md)

## Proof depends on

None.

## Sources

- H. Chiba, [A proof of the Kuramoto conjecture for a bifurcation structure of the infinite dimensional Kuramoto model](https://arxiv.org/abs/1008.0249v2), *Ergodic Theory and Dynamical Systems* 35 (2015), §1 (unimodality), Proposition 3.2 and its proof, (3.12)–(3.15), Lemma 3.3(i), specialized to the densities of Corollary 3.6.
