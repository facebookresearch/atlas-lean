# De Casteljau subdivision of Bézier curves

Let $p$ be the Bézier curve with control points $c_0, \dots, c_n$ and let $c^r_i$ be the points of the de Casteljau triangle at parameter $s \in (0,1)$. Then $(c^0_0, c^1_0, \dots, c^n_0)$ is the control polygon of the curve $t \mapsto p(st)$, and $(c^n_0, c^{n-1}_1, \dots, c^0_n)$ is the control polygon of $t \mapsto p(s + (1 - s)t)$, both for $t \in [0,1]$.

## Proof depends on

- [The de Casteljau algorithm](the-de-casteljau-algorithm.md)

## Sources

- M. S. Floater, [*Lecture 8: Bézier curves*](https://www.uio.no/studier/emner/matnat/math/MAT3110/h26/undervisningsmateriale/bezier1.pdf), University of Oslo, October 8, 2018, §4 (the de Casteljau triangle and its intermediate points).
- G. Farin, [*Curves and Surfaces for Computer Aided Geometric Design: A Practical Guide*](https://s3-us-west-1.amazonaws.com/ptab-filings%2FIPR2022-01591%2F1025), Academic Press, 1988, §§7.1–7.2, pp. 74–76 (public scan: PTAB exhibit EX-1025).
