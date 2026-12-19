# Decay of superlevel measures for the maximal gradient

Let $n\ge1$ be an integer, $1\le p<\infty$ and $u\in W^{1,p}(\mathbb R^n)$ be real valued. Write $G=|\nabla u|$ for the Euclidean length of the weak gradient. For Lebesgue measure and open Euclidean balls centered at $x$, put

$$
MG(x)=\sup_{r>0}\frac{1}{|B(x,r)|}\int_{B(x,r)}G(y)\,dy.
$$

Then

$$
\lim_{\lambda\to+\infty}\lambda^p\bigl|\{x\in\mathbb R^n:MG(x)>\lambda\}\bigr|=0.
$$

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Euclidean space $\mathbb{R}^n$](../../function-spaces/sobolev-embedding-theorem/e.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Fractional maximal function with a radius cutoff](fractional-maximal-averages-of-sobolev-gradients/fractional-maximal-function-with-a-radius-cutoff.md): order zero and no upper cutoff.

## Proof depends on

- [Input-tail bound for centered maximal averages](level-set-bounds-for-centered-maximal-averages/input-tail-bound-for-centered-maximal-averages.md): use the input $G$, including at $p=1$.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the integrable majorant for the input tails is $G^p$.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf), Department of Mathematics, Aalto University, 2026 (PDF of 20 September 2026), §5.1, Definition 5.1, p. 121 (centered maximal function); §5.6, [Remark 5.62, p. 156](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=159) (the limit for the maximal gradient and the input-tail estimate for all finite exponents starting at one).
