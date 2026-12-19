# Layer-cake bound on distributional total variation

Let $d\ge 1$ and let $\Omega\subseteq\mathbb R^d$ be nonempty and open. For any real $u\in L^1(\Omega)$, put $E_t=\{x\in\Omega:u(x)>t\}$ for $t\in\mathbb R$. Then

$$
\operatorname{TV}(u;\Omega)\le\int_{\mathbb R}\operatorname{Per}(E_t;\Omega)\,dt.
$$

Here $\operatorname{TV}$ is distributional total variation, $\operatorname{Per}$ is perimeter relative to $\Omega$, and the Lebesgue integral may be infinite. If it is finite, then $u\in\mathrm{BV}(\Omega)$.

## Depends on

- [Distributional total variation and the space $\mathrm{BV}(\Omega)$](multidimensional-total-variation-and-bv-space.md)
- [Distributional perimeter relative to an open set](relative-perimeter.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Signed layer-cake identity for divergence tests](layer-cake-for-divergence-tests.md)
- [Distributional perimeter relative to an open set](relative-perimeter.md)
- [Distributional total variation and the space $\mathrm{BV}(\Omega)$](multidimensional-total-variation-and-bv-space.md)

## Sources

- Ke Liang Xiao, [*An introduction to functions of bounded variation, sets of finite perimeter and some applications to geometric variational problems*](https://mcgill.scholaris.ca/server/api/core/bitstreams/12eb2db7-a327-45c8-91ce-90bb312e2c45/content), MSc thesis, McGill University, 2022, Appendix B, pp. 82–83, (B.0.2)–(B.0.3) and the sentence following (B.0.3).
- Connor Mooney, [*Minimal Surfaces*](https://webapps.math.uci.edu/~mooneycr/MinimalSurfaces_Notes.pdf), lecture notes, PDF dated 19 August 2015, §2.1, Definition 2, p. 4, for the relative perimeter convention.
