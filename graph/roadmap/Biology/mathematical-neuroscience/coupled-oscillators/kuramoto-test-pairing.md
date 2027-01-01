# Range of the Kuramoto test pairing

Let $H=L^2(g\,d\omega)$ and let $\iota:H\to X_-'$ pair a function with the reflected analytic tests for $g$.

- For the standard Gaussian the inclusion $\operatorname{Exp}_-\to H$ is continuous with dense image. Thus $\operatorname{Exp}_-\subset H\subset\operatorname{Exp}_-'$ is a rigged Hilbert space.
- For an even, bounded rational probability density strictly decreasing on $[0,\infty)$, $H_-$ is not dense in $H$. The restriction of $\iota$ to $H_+$ has finite-dimensional range: for $q,\phi\in H_+$,

    $$
    \langle\iota(q)\mid\phi^*\rangle=
    2\pi i\sum_{z\in S}\operatorname{Res}_{w=z}\big(q(w)\phi(w)g(w)\big),
    $$

    where $S$ is the set of distinct poles of $g$ in the open upper half-plane. This is a statement about the image of $H_+$, not the dimension of the entire dual.

## Depends on

- [Analytic test spaces for the Kuramoto equation](kuramoto-test-spaces.md)

## Proof depends on

None.

## Sources

- H. Chiba, [A proof of the Kuramoto conjecture for a bifurcation structure of the infinite dimensional Kuramoto model](https://arxiv.org/abs/1008.0249v2), *Ergodic Theory and Dynamical Systems* 35 (2015), (5.7), Proposition 5.3(iii)–(iv), start of §5.3 and Proposition 5.16, (5.56).
