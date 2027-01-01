# Shephard input and output distance functions

Shephard's distance functions measure how far an input bundle can be radially shrunk, or an output bundle radially expanded, while staying feasible. Under free disposal they give a complete functional description of a multi-input, multi-output technology.

**Setting.** Let $x\in\mathbb{R}^n_+$ be inputs and $y\in\mathbb{R}^m_+$ outputs. A technology is described by input requirement sets $L(y)=\{x:(x,y)\text{ feasible}\}$ and output sets $P(x)=\{y:(x,y)\text{ feasible}\}$. Assume each $L(y)$ with $y\neq 0$ is nonempty, closed and does not contain $0$, and each $P(x)$ is compact.

**Definition (Shephard distance functions).** For $y\ne0$ and any $x\ge0$, put $D_i(y,x)=\sup\{\lambda>0:x/\lambda\in L(y)\}$, taking the empty supremum to be $0$. For any $x,y\ge0$ put $D_o(x,y)=\inf\{\theta>0:y/\theta\in P(x)\}$, taking the empty infimum to be $+\infty$.

**Conventions.**

- For $y\ne0$ and $x\in L(y)$, $D_i(y,x)\in[1,\infty)$ and the supremum is attained. If $L(y)$ also satisfies input free disposal, then $x\in L(y)$ iff $D_i(y,x)\ge1$.
- If $P(x)$ is nonempty, compact and satisfies output free disposal, then $D_o(x,y)\le1$ iff $y\in P(x)$ and $D_o(x,0)=0$.
- Both distances are positively homogeneous of degree one in the bundle being scaled, with extended-real values allowed for $D_o$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Chambers, Chung and Fare (1998), Profit, directional distance functions, and Nerlovian efficiency, Journal of Optimization Theory and Applications 98(2), 351-364: [doi:10.1023/a:1022637501082](https://doi.org/10.1023/a:1022637501082)
- Luenberger (1992), Benefit functions and duality, Journal of Mathematical Economics 21(5), 461-481: [doi:10.1016/0304-4068(92)90035-6](https://doi.org/10.1016/0304-4068(92)90035-6)
