# One-step contraction at step size 1/20

Let $d\ge 1$ be an integer, let $x,\mu\in\mathbb R^d$, and set $D=\|x-\mu\|_2>0$. Let $s\in\mathbb R$ satisfy $19D/20\le s\le 5D/4$, and let $g\in\mathbb R^d$ satisfy $\|g\|_2=1$ and $\langle g,\mu-x\rangle\ge D/15$. With the Euclidean norm and inner product, the update $x^+=x+(s/20)g$ satisfies

$$
\|x^+-\mu\|_2^2\le\left(1-\frac{1}{500}\right)\|x-\mu\|_2^2.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- Y. Cherapanamjeri, N. Flammarion, and P. L. Bartlett, "Fast Mean Estimation with Sub-Gaussian Rates", Proceedings of the 32nd Conference on Learning Theory (COLT 2019), PMLR 99, 786–806, Appendix G, proof of Theorem 1, Case 1. https://proceedings.mlr.press/v99/cherapanamjeri19b/cherapanamjeri19b.pdf
