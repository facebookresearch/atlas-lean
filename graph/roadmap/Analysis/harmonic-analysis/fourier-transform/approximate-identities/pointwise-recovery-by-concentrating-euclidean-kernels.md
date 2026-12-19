# Pointwise recovery by concentrating Euclidean kernels

For each $\varepsilon>0$, let $K_\varepsilon:\mathbb R^n\to\mathbb C$ be Lebesgue integrable, where $n\ge1$. Suppose that

$$
 \int_{\mathbb R^n} K_\varepsilon(y)\,dy=1,\qquad
 M=\sup_{\varepsilon>0}\int_{\mathbb R^n}|K_\varepsilon(y)|\,dy<\infty,
$$

and that for every $\delta>0$ the absolute mass $\int_{|y|>\delta}|K_\varepsilon(y)|\,dy$ tends to zero as $\varepsilon\downarrow0$.

Let $f:\mathbb R^n\to\mathbb C$ be bounded and Lebesgue integrable. At each point $x$ where $f$ is continuous,

$$
 (K_\varepsilon*f)(x)=\int_{\mathbb R^n}K_\varepsilon(y)f(x-y)\,dy
 \ \longrightarrow\ f(x)\qquad (\varepsilon\downarrow0).
$$

If $f$ is continuous and vanishes outside a compact set, the convergence is uniform on the whole space:

$$
 \lim_{\varepsilon\downarrow0}\sup_{x\in\mathbb R^n}|(K_\varepsilon*f)(x)-f(x)|=0.
$$

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§3.8, Definition 3.19 and Theorem 3.20, p. 81](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=84); [proof of the pointwise and uniform conclusions, p. 82](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=85).
