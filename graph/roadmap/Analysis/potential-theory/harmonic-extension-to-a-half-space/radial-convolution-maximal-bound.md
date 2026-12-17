# Maximal bound for radially nonincreasing convolution kernels

Let $n\ge 1$ be an integer and use Lebesgue measure on $\mathbb R^n$. Let $f:\mathbb R^n\to\mathbb R$ be measurable and integrable in absolute value on every compact set. Suppose $\phi\in L^1(\mathbb R^n)$ has a representative $\phi(z)=h(|z|)$ for a nonincreasing function $h:[0,\infty)\to[0,\infty)$, where $|z|$ is the Euclidean norm. For $r>0$ let $B(x,r)=\{w\in\mathbb R^n:|w-x|<r\}$ and write $|B(x,r)|$ for its Lebesgue volume. Define the centered maximal function by

$$
Mf(x)=\sup_{r>0}\frac{1}{|B(x,r)|}\int_{B(x,r)}|f(w)|\,dw.
$$

For every $x\in\mathbb R^n$ with $Mf(x)<\infty$,

$$
\sup_{\varepsilon>0}\int_{\mathbb R^n}|f(x-z)|\,\varepsilon^{-n}\phi(z/\varepsilon)\,dz
\le \|\phi\|_1 Mf(x).
$$

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

None.

## Sources

- Juha Kinnunen, *Real Analysis*, Department of Mathematics, Aalto University, 2026 edition, [§3.3, Theorem 3.13 and its proof, pp. 65–66](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=68).
