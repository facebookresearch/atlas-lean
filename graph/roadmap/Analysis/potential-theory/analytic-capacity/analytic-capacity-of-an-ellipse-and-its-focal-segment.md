# Analytic capacity of a filled ellipse and its focal segment

Fix $c>0$ and $s\ge0$. Set $K_s=\{z\in\mathbb C:|z-c|+|z+c|\le 2c\cosh s\}$. For $s>0$ this is the filled ellipse with semiaxes $a=c\cosh s$ and $b=c\sinh s$; $K_0=[-c,c]$. Their analytic capacities are

$$
\gamma(K_s)=\frac{ce^s}{2}=\frac{a+b}{2},\qquad \gamma([-c,c])=\frac c2,
$$

where at $s=0$ take $a=c$, $b=0$. More precisely, put $R=e^s$ and $J_s(w)=\tfrac c2(Rw+(Rw)^{-1})$ on $|w|>1$; $J_s$ maps $\{|w|>1\}$ bijectively onto $\mathbb C\setminus K_s$. Call an admissible function for $K_s$ (as in the definition of analytic capacity) an extremizer when its derivative at infinity, $\lim_{z\to\infty}zf(z)$, has modulus $\gamma(K_s)$. The extremal function normalized to have positive derivative at infinity is $f_s(z)=1/J_s^{-1}(z)$ on $\mathbb C\setminus K_s$. Every extremizer on this exterior is a constant of modulus one times $f_s$; no boundary values on $K_s$ are prescribed.

## Depends on

- [Analytic capacity](analytic-capacity.md)

## Proof depends on

- [Open Bernstein ellipse](../../approximation-theory/chebyshev-series-and-interpolation/bernstein-ellipse.md)
- [An injective holomorphic map is biholomorphic onto its image](../../complex-analysis/geometric-function-theory/injective-holomorphic-maps/is-biholomorphic-on-image-of-inj-on.md)
- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/riemann-removable-singularity.md)
- [Schwarz lemma: a holomorphic map f of the unit disc into itself with f(0) = 0 satisfies |f(z)| ≤ |z| for every z in the disc](../../complex-analysis/geometric-function-theory/schwarz-pick-lemma/schwarz-lemma.md)
- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../complex-analysis/cauchy-theory/maximum-modulus-principle.md)

## Expansion

A good expansion links:

- A page stating that $K_s$ is the filled ellipse with semiaxes $c\cosh s$ and $c\sinh s$ for $s>0$, and the segment $[-c,c]$ for $s=0$.
- A page stating that $|\Phi(v)-c|+|\Phi(v)+c|=c(|v|+|v|^{-1})$ for $\Phi(v)=\tfrac c2(v+v^{-1})$, so that $J_s$ maps $\{|w|>1\}$ bijectively onto $\mathbb C\setminus K_s$.
- A page stating that, if a holomorphic bijection $J$ of $\{|w|>1\}$ onto $\mathbb C\setminus K$ has $J(w)/w\to\kappa>0$ as $w\to\infty$, then $\gamma(K)=\kappa$ and every extremizer is a constant of modulus one times $1/J^{-1}$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=234), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.3.4, (6.3.10) and the description of the confocal level curves, printed p. 224, for the elliptic coordinates and their confocal ellipses.

- M. Younsi and T. Ransford, *Computation of analytic capacity and applications to the subadditivity problem*, Comput. Methods Funct. Theory 13 (2013), 337–382, §2, p. 3 of arXiv:1209.3326v2. The normalized extremal function exists and is unique on the unbounded complementary component for positive capacity; for a connected compact set of positive capacity it is the normalized conformal map to the disk. In particular a segment has capacity one quarter of its length. The mapping property of the explicit exterior coordinate for the ellipse and the resulting half-sum of the semiaxes are derived here.
