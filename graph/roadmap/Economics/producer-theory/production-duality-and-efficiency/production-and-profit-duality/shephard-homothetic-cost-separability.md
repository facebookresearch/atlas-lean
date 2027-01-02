# Radially scaled input sets and separable cost

The cost function of a homothetic single-output technology factors into an output term times a unit cost term. Conversely, on an output interval where the input requirement sets are closed, convex and freely disposable, such a cost function with positive factors and strictly increasing output term makes the input requirement sets radial multiples of one set; the production function itself need not be homothetic then. Homogeneity of degree $k$ gives the $1/k$ power of output as the output term.

**Setting.** Let $f:\mathbb{R}^n_+\to\mathbb{R}_+$ be continuous and nondecreasing with input requirement sets $L(y)=\{x:f(x)\ge y\}$ nonempty for $y$ in an interval $I\subseteq(0,\infty)$. Cost is $C(w,y)=\min\{w\cdot x:x\in L(y)\}$ for $w\in\mathbb{R}^n_{++}$. Call $f$ homothetic if $f=\varphi\circ g$ with $g$ continuous, nondecreasing, positively linearly homogeneous and $\varphi$ continuous and strictly increasing with $\varphi(0)=0$.

**Theorem (Shephard 1953).**

1. If $f=\varphi\circ g$ is homothetic, then for $y\in I$,

    $$
    C(w,y)=\varphi^{-1}(y)\,c(w),\qquad c(w)=\min\{w\cdot x:g(x)\ge 1\}.
    $$

2. Conversely, if each $L(y)$ with $y\in I$ is closed, convex and freely disposable and $C(w,y)=h(y)c(w)$ there with $h>0$ strictly increasing and $c>0$, then $L(y)=h(y)L^1$ for $y\in I$, where $L^1=\{x\ge0:w\cdot x\ge c(w)\ \forall w\gg0\}$. Thus homotheticity of the input requirement sets is established on the stated output interval. It does not follow that $f$ is homothetic: with one input let $f(x)=x$ on $[0,1]$, $f(x)=1$ on $[1,2]$ and $f(x)=x-1$ for $x\ge2$. Then $C(w,y)=w\,h(y)$ with $h(y)=y$ for $0<y\le1$ and $h(y)=y+1$ for $y>1$, but $\varphi\circ g$ is strictly increasing for every nonzero linear $g$, and $f$ is not.
3. If $f$ is positively homogeneous of degree $k>0$, then $C(w,y)=y^{1/k}c(w)$ with $c(w)=C(w,1)$.

## Depends on

None.

## Proof depends on

- [Expenditure is homogeneous of degree one in prices](../../../consumer-theory/expenditure-function/expenditure-smul.md)

## Sources

- Shephard (1953), Cost and Production Functions, Princeton University Press; review record of the book in Naval Research Logistics Quarterly (1954): [doi:10.1002/nav.3800010218](https://doi.org/10.1002/nav.3800010218)
