# Jacobi eigenfunction moments for the Wright–Fisher martingale problem

Fix $\theta_1,\theta_2>0$ and put $\theta=\theta_1+\theta_2$. For each $x\in[0,1]$, let $X=(X_t)_{t\ge 0}$ be any $[0,1]$-valued solution of the [Wright–Fisher martingale problem](../../wright-fisher-diffusion-with-mutation/two-way-mutation-and-selection-wright-fisher-mar.md) with these mutation parameters, zero selection, and $X_0=x$ almost surely. Its generator on polynomials is $Lp(u)=\tfrac12 u(1-u)p''(u)+\tfrac12(\theta_1-\theta u)p'(u)$. For each integer $n\ge 0$, let $R_n$ be the degree-$n$ polynomial in the [Jacobi eigenbasis](../../wright-fisher-diffusion-with-mutation/jacobi-eigenbasis-with-mutation.md) of $L$, orthonormal for $\mathrm{Beta}(\theta_1,\theta_2)$. Write $\mathbb E_x$ for expectation under the law of the chosen solution. For every integer $n\ge 0$ and every $t\ge 0$,

$$\mathbb E_x[R_n(X_t)]=\exp\!\left(-\tfrac12 n(n+\theta-1)t\right)R_n(x).$$

## Depends on

- [Jacobi eigenbasis of the Wright–Fisher generator with mutation](../../wright-fisher-diffusion-with-mutation/jacobi-eigenbasis-with-mutation.md)
- [Martingale problem for the Wright-Fisher diffusion with selection and two-way mutation](../../wright-fisher-diffusion-with-mutation/two-way-mutation-and-selection-wright-fisher-mar.md)

## Proof depends on

None.

## Sources

- R. C. Griffiths and D. Spanò, “Diffusion processes and coalescent trees,” in Probability and Mathematical Genetics: Papers in Honour of Sir John Kingman, Cambridge University Press (2010), arXiv:1003.4650v1, Section 1, equations (1.4) and (1.7) and the paragraph following (1.7).
