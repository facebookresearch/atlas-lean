# Spherical averages converge to the center value

**Lemma (Hunter, proof of Theorem 2.1, after equation (2.4), p. 20).** Let $n\ge 2$ be an integer and let $|\cdot|$ be the Euclidean norm on $\mathbb R^n$. Let $\Omega\subset\mathbb R^n$ be open, let $u\in C^2(\Omega)$ be real-valued, and fix $x\in\Omega$. For $r>0$ small enough that the closed ball of radius $r$ about $x$ lies in $\Omega$, write $S_r(x)=\{y\in\mathbb R^n:|y-x|=r\}$. Let $dS$ denote the $(n-1)$-dimensional surface measure on $S_r(x)$, and let $a_r=\int_{S_r(x)}1\,dS$ be the sphere’s surface area. Then

$$
\lim_{r\downarrow 0}\frac{1}{a_r}\int_{S_r(x)}u(y)\,dS(y)=u(x).
$$

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Sources

- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf), UC Davis, June 18, 2014, §2.1, proof of Theorem 2.1, immediately after equation (2.4), p. 20.
