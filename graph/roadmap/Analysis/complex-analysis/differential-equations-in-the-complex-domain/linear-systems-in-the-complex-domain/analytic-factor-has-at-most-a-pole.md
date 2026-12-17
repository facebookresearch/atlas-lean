# At a simple singularity the analytic factor has at most a pole

Let $a\in\mathbb C$ and $\varepsilon>0$, and let $A$ be a holomorphic $n\times n$ matrix function on $0<|z-a|<\varepsilon$ with a [simple singularity](../simple-singularity-of-a-linear-system.md) at $a$. Let $W(z)=U(z)(z-a)^M$ be a fundamental matrix of $w'=A(z)w$ on the slit disc $0<|z-a|<\varepsilon$, $z-a\notin(-\infty,0]$, with $M\in\mathbb C^{n\times n}$ constant, $U$ holomorphic on the whole punctured disc $0<|z-a|<\varepsilon$, and $(z-a)^M$ the [power with a matrix exponent](../power-of-a-complex-variable-with-matrix-exponent.md). Then $U$ has at most a pole at $a$: there are an integer $N\ge0$ and $C,\delta>0$ with

$$
\|U(z)\|\le C\,|z-a|^{-N}\qquad(0<|z-a|<\delta),
$$

so that $(z-a)^N U(z)$ extends holomorphically across $a$.

## Depends on

- [Fundamental matrix at an isolated singularity](../fundamental-matrix-at-an-isolated-singularity.md)
- [Simple singularity of a complex linear system](../simple-singularity-of-a-linear-system.md)
- [Power of a complex variable with a matrix exponent](../power-of-a-complex-variable-with-matrix-exponent.md)

## Proof depends on

- [Radial bound for solutions near a simple singularity](radial-bound-near-a-simple-singularity.md)
- [Riemann's theorem on removable singularities](../../cauchy-theory/isolated-singularities/riemann-removable-singularity.md)

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, read in the [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf) (page numbers from that version): §4.3, proof of Theorem 4.9, p. 133 (it suffices to show that $U$ can have at most a pole; the radial estimate of every solution gives this).
