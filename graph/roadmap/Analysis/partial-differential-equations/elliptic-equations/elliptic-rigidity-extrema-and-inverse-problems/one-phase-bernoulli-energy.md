# One-phase Bernoulli energy

Let $D\subset\mathbb R^n$ be a bounded domain, $n\ge 2$, and let $u\in H^1(D)$ be real and nonnegative almost everywhere. The one-phase Bernoulli energy with unit coefficient on the positive phase is

$$
J_D(u)=\int_D\bigl(|\nabla u(x)|^2+\mathbf 1_{\{u>0\}}(x)\bigr)\,dx
      =\int_D|\nabla u(x)|^2\,dx+|\{x\in D:u(x)>0\}|.
$$

Here $\nabla u$ is the vector of first weak derivatives, $|\nabla u|$ is its Euclidean norm, and the last term is Lebesgue volume. The indicator is one where $u$ is strictly positive and zero elsewhere.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Weak derivative of order `m` on a set](../../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)

## Sources

- X. Fernández-Real, [*Overview and recent progress on the classical Bernoulli free boundary problem*](https://arxiv.org/pdf/2611.26636v1#page=2), §1, (2), p. 2, and §2, opening display, p. 4. The [arXiv:2611.26636v1 listing](https://arxiv.org/abs/2611.26636v1) identifies the accepted version at SeMA Journal (listing read 20 December 2026).
