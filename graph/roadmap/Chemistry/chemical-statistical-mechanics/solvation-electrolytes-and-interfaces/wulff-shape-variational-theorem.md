# Wulff Theorem on Equilibrium Crystal Shapes

Among all sets of finite perimeter with prescribed volume, the anisotropic surface energy $\int\gamma(\nu)\,dA$ is minimized exactly by translates of the suitably dilated Wulff shape, which is therefore the equilibrium shape of a crystal or droplet.

Let $n\geq 2$ and let $\gamma:S^{n-1}\to(0,\infty)$ be continuous. Define the Wulff shape

$$
\mathcal{W}=\left\{x\in\mathbb{R}^n:x\cdot\nu\leq\gamma(\nu)\text{ for all }\nu\in S^{n-1}\right\},
$$

a compact convex set containing a ball about the origin. For a set $E\subset\mathbb{R}^n$ of finite perimeter with reduced boundary $\partial^{\ast}E$ and measure-theoretic outer unit normal $\nu_E$, define

$$
\mathcal{F}(E)=\int_{\partial^{\ast}E}\gamma(\nu_E)\,d\mathcal{H}^{n-1}.
$$

Then $\mathcal{F}(\mathcal{W})=n\lvert\mathcal{W}\rvert$, and for every set $E$ of finite perimeter with $0<\lvert E\rvert<\infty$,

$$
\mathcal{F}(E)\geq n\lvert\mathcal{W}\rvert^{1/n}\lvert E\rvert^{(n-1)/n},
$$

with equality if and only if $E=x_0+\lambda\mathcal{W}$ up to a Lebesgue-null set, for some $x_0\in\mathbb{R}^n$ and $\lambda=(\lvert E\rvert/\lvert\mathcal{W}\rvert)^{1/n}$. Consequently, for each $m>0$ the minimizers of $\mathcal{F}$ among sets of volume $m$ are exactly the translates of $(m/\lvert\mathcal{W}\rvert)^{1/n}\mathcal{W}$.

## Context

The Wulff construction predicts equilibrium shapes of crystals, faceted nanoparticles and anisotropic droplets from the orientation dependence of the surface tension. It is the rigorous foundation of crystal-shape theory and of anisotropic isoperimetric inequalities.

## Depends on

None.

## Proof depends on

None.

## Expansion

The support function $h_{\mathcal{W}}$ satisfies $h_{\mathcal{W}}\leq\gamma$ with equality at $\mathcal{H}^{n-1}$-almost every normal of $\partial\mathcal{W}$, which gives $\mathcal{F}(\mathcal{W})=\int_{\partial\mathcal{W}}x\cdot\nu\,d\mathcal{H}^{n-1}=n\lvert\mathcal{W}\rvert$ by the divergence theorem. The inequality follows from Brunn-Minkowski: $\mathcal{F}(E)\geq\lim_{t\downarrow 0}(\lvert E+t\mathcal{W}\rvert-\lvert E\rvert)/t\geq n\lvert\mathcal{W}\rvert^{1/n}\lvert E\rvert^{(n-1)/n}$, or, following Fonseca and Muller, from a Gromov-Knothe transport map between $E$ and $\mathcal{W}$. Uniqueness is the delicate part and uses that equality forces the transport map to be a translation-dilation, via the arithmetic-geometric mean equality case and an indecomposability argument for sets of finite perimeter. Prerequisites are De Giorgi's structure theory of sets of finite perimeter, the anisotropic first variation, the Knothe or Brenier transport map with its regularity, and the equality case of the arithmetic-geometric mean inequality.

## Sources

- J. E. Taylor, Crystalline variational problems, Bull. Amer. Math. Soc. 84 (1978) 568-588. [doi:10.1090/S0002-9904-1978-14499-1](https://doi.org/10.1090/S0002-9904-1978-14499-1)
- I. Fonseca and S. Muller, A uniqueness proof for the Wulff theorem, Proc. R. Soc. Edinb. A 119 (1991) 125-136. [doi:10.1017/S0308210500028365](https://doi.org/10.1017/S0308210500028365)
