# Signed layer-cake identity for divergence tests

Let $d\ge 1$ and let $\Omega\subseteq\mathbb R^d$ be nonempty and open. For a real $u\in L^1(\Omega)$ write $E_t=\{x\in\Omega:u(x)>t\}$ for $t\in\mathbb R$. For every continuously differentiable vector field $\varphi:\Omega\to\mathbb R^d$ with compact support in $\Omega$,

$$
\int_\Omega u(x)\operatorname{div}\varphi(x)\,dx
=\int_{-\infty}^{\infty}\left(\int_{E_t}\operatorname{div}\varphi(x)\,dx\right)dt.
$$

Here $\operatorname{div}\varphi=\sum_{i=1}^d\partial_i\varphi_i$. Both integrations are with respect to Lebesgue measure, with the spatial integral taken first on the right.

## Depends on

- [Distributional total variation and the space $\mathrm{BV}(\Omega)$](multidimensional-total-variation-and-bv-space.md): the divergence and test fields.
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Indicator function of a set](../../../Algebra/algebraic-identities/indicator-one.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)

## Sources

- Ke Liang Xiao, [*An introduction to functions of bounded variation, sets of finite perimeter and some applications to geometric variational problems*](https://mcgill.scholaris.ca/server/api/core/bitstreams/12eb2db7-a327-45c8-91ce-90bb312e2c45/content), MSc thesis, McGill University, 2022, Appendix B, pp. 81–82, (B.0.1)–(B.0.2).
