# Scale elasticity equals inverse cost elasticity

At a cost-minimizing input bundle, the elasticity of scale of a production function equals the reciprocal of the output elasticity of cost. Returns to scale can therefore be read off the sign of the slope of the average cost curve at that output.

**Setting.** Let $f:\mathbb{R}^n_{++}\to(0,\infty)$ be continuously differentiable with elasticity of scale

$$
\varepsilon(x)=\frac{d\ln f(\lambda x)}{d\ln\lambda}\Big|_{\lambda=1}=\frac{\sum_ix_if_i(x)}{f(x)}.
$$

Let $C(w,y)=\min\{w\cdot x:f(x)\ge y\}$ with $w\in\mathbb{R}^n_{++}$, and suppose $x^*\in\mathbb{R}^n_{++}$ is cost-minimizing for $(w,y)$, $y>0$, with $f(x^*)=y$, $w=\mu\nabla f(x^*)$ for some $\mu>0$, and $C$ differentiable in $y$ with $\partial C/\partial y=\mu$.

**Theorem (Hanoch 1975).**

$$
\varepsilon(x^*)=\frac{C(w,y)}{y\,\partial C(w,y)/\partial y}=\left(\frac{\partial\ln C}{\partial\ln y}\right)^{-1}.
$$

Thus $\varepsilon(x^*)$ is greater than, equal to or less than one iff the derivative of average cost $C/y$ in $y$ at this output is negative, zero or positive. A zero derivative at one output does not make average cost constant nearby.

**Proof.** $\sum_ix_i^*f_i(x^*)=\sum_ix_i^*w_i/\mu=C/\mu$; divide by $y=f(x^*)$ and use $\mu=\partial C/\partial y$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Hanoch (1975), The elasticity of scale and the shape of average costs, American Economic Review 65(3), 492-497 (cited from the original journal; no verified DOI).
- Related verified record: Panzar and Willig (1977), Economies of scale in multi-output production, Quarterly Journal of Economics 91(3), 481-493: [doi:10.2307/1885979](https://doi.org/10.2307/1885979)
- Related verified record by the same author: Hanoch (1975), Production and demand models with direct or indirect implicit additivity, Econometrica 43(3), 395-419: [doi:10.2307/1914273](https://doi.org/10.2307/1914273)
