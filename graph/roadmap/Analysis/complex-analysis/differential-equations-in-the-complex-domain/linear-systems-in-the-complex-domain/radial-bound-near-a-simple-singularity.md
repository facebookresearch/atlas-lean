# Radial bound for solutions near a simple singularity

Let $a\in\mathbb C$, $\varepsilon>0$ and $0<r_0<\varepsilon$, and let $A$ be a holomorphic $n\times n$ matrix function on $0<|z-a|<\varepsilon$ with $\|A(z)\|\le m/|z-a|$ for $0<|z-a|\le r_0$, where $m\ge0$. Let $w$ be a holomorphic solution of $w'=A(z)w$ on the slit disc $S=\{z: 0<|z-a|<\varepsilon,\ z-a\notin(-\infty,0]\}$. Then for every $z\in S$ with $|z-a|\le r_0$,

$$
|w(z)|\le\Bigl(\sup_{\zeta\in S,\ |\zeta-a|=r_0}|w(\zeta)|\Bigr)\Bigl(\frac{r_0}{|z-a|}\Bigr)^{m},
$$

the bound being trivial when the supremum is infinite. Such an $m$ exists for every $r_0$ when $a$ is a [simple singularity](../simple-singularity-of-a-linear-system.md).

## Depends on

- [Simple singularity of a complex linear system](../simple-singularity-of-a-linear-system.md)
- [Analytic initial-value problem in the complex domain](../analytic-initial-value-problem.md)

## Proof depends on

- [Gronwall inequality in integral form](../../../ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md): applied along each ray from $a$.

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, read in the [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf) (page numbers from that version): §4.3, proof of Theorem 4.9, p. 133 (polar coordinates, the integral equation along a ray, Gronwall, and the maximum over the angle).
