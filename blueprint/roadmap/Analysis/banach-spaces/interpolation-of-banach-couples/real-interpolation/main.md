# Real interpolation of Banach couples

Let $\mathbb K=\mathbb R$ or $\mathbb C$. A compatible Banach couple $(A_0,A_1)$ consists
of Banach spaces continuously and injectively embedded in one Hausdorff topological vector
space. Give $A_0+A_1$ the norm $\inf_{x=x_0+x_1}(\|x_0\|+\|x_1\|)$ and set, for $t>0$,

$$K(t,x)=\inf_{x=x_0+x_1}\big(\|x_0\|_{A_0}+t\|x_1\|_{A_1}\big).$$

For $0<\theta<1$ and $1\le q<\infty$, define $(A_0,A_1)_{\theta,q}$ by finiteness of
$\left(\int_0^\infty[t^{-\theta}K(t,x)]^q\,dt/t\right)^{1/q}$, with this norm.
For $q=\infty$, use $\sup_{t>0}t^{-\theta}K(t,x)$. These spaces are Banach.

If $(B_0,B_1)$ is another compatible couple and a linear map $T:A_0+A_1\to B_0+B_1$
maps $A_j$ into $B_j$ with norm at most $M_j\ge0$, then it maps the corresponding
interpolation spaces continuously, with norm at most $M_0^{1-\theta}M_1^\theta$.
Positive powers of $0$ are interpreted as $0$; no endpoint $\theta=0,1$ is included.

## Idea

The parameter $t$ measures the cost of placing part of a vector in each endpoint space.
Integrating these costs produces intermediate norms, while rescaling $t$ transfers endpoint
operator bounds to the geometric-mean bound.

## Depends on

- [Normed vector spaces](../../normed-spaces/normed-space.md)

## Proof depends on

- [Completeness of Lp](../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md)

## Expansion

Separate compatible couples and their Banach sum, the $K$-functional, the finite-$q$ and
supremum constructions, completeness, and the exact operator estimate. Include zero endpoint
bounds and distinguish membership in the sum from membership in an interpolation space.

## Sources

- Jöran Bergh and Jörgen Löfström, *Interpolation Spaces: An Introduction*.
- Colin Bennett and Robert Sharpley, *Interpolation of Operators*.
