# Lieb Exact Residual Entropy of Square Ice

The number of ice-rule arrow configurations on a large square-lattice torus with $N$ vertices grows like $W^N$ with $W=(4/3)^{3/2}\approx1.5396$, exceeding Pauling's estimate $3/2$.

For integers $m,n\geq1$ let $\Lambda_{m,n}=\mathbb{Z}/m\mathbb{Z}\times\mathbb{Z}/n\mathbb{Z}$ be the discrete torus, a 4-regular graph with $N=mn$ vertices and $2mn$ edges joining each vertex to its horizontal and vertical neighbours. An ice configuration is an orientation of every edge such that each vertex has exactly two incoming and two outgoing edges (the two-in two-out ice rule). Let $Z(m,n)\geq1$ be the number of ice configurations on $\Lambda_{m,n}$.

**Theorem.** The limit below exists and

$$
W=\lim_{m,n\to\infty}Z(m,n)^{1/(mn)}=\left(\frac{4}{3}\right)^{3/2}=\frac{8}{3\sqrt{3}}=1.5396007\ldots
$$

In particular the residual entropy per vertex is $\log W=\frac{3}{2}\log\frac{4}{3}$, which is strictly larger than Pauling's mean-field value $\log\frac{3}{2}$.

## Context

Square ice is the two-dimensional model of the proton disorder in water ice that produces its measured residual entropy at zero temperature; Lieb's exact solution, the zero-field six-vertex model at the ice point, confirmed that Pauling's estimate is remarkably accurate and launched the exact theory of vertex models.

## Depends on

None.

## Proof depends on

None.

## Expansion

One writes $Z(m,n)$ as the trace of the $n$-th power of a $2^m\times2^m$ row transfer matrix, which conserves the number of up arrows, so that the growth rate is governed by its Perron-Frobenius eigenvalue in the sector with half the arrows up. A Bethe ansatz eigenvector is constructed for each sector, and the corresponding eigenvalue is computed in the limit $m\to\infty$ by solving the linear integral equation for the density of Bethe roots by Fourier transform, giving $(4/3)^{3/2}$. The double limit's existence follows from sub- and supermultiplicativity estimates for the counts under gluing of tori. Key sub-lemmas are the transfer matrix identity, a rigorous proof that the Bethe ansatz vector is the Perron-Frobenius eigenvector of the relevant sector, the asymptotic analysis of the Bethe equations, and the existence of the free-energy limit independent of aspect ratio.

## Sources

- [E. H. Lieb, Residual entropy of square ice, Physical Review 162 (1967) 162-172](https://doi.org/10.1103/PhysRev.162.162)
