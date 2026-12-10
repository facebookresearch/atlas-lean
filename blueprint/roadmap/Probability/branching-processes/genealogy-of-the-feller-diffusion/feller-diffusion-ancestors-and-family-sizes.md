# Feller diffusion ancestors and family sizes

This page reads the transition law of the Feller diffusion genealogically. It asks how many time-$0$ ancestors the population at time $t$ has, how large their families are, and how likely extinction by time $t$ is, in the branching-process limits that give the diffusion.

The Feller diffusion with parameter $\alpha\in\mathbb R$ has generator

$$\mathcal L=\tfrac12x\frac{\partial^2}{\partial x^2}+\alpha x\frac{\partial}{\partial x},$$

equivalently $dX=\sqrt{X}\,dW+\alpha X\,dt$, where $W$ is a standard Brownian motion. Set

$$\mu(t;\alpha)=\frac{2\alpha e^{\alpha t}}{e^{\alpha t}-1},\qquad\beta(t;\alpha)=\frac{e^{\alpha t}-1}{2\alpha}\quad(\alpha\ne0),\qquad\mu(t;0)=\frac2t,\ \beta(t;0)=\frac t2,$$

and write $\mu(t),\beta(t)$ when $\alpha$ is fixed.

The Feller diffusion is the limit of a linear birth-death process with birth and death rates $\tfrac12\epsilon^{-1}\pm\tfrac12\alpha+O(\epsilon)$ and population scaled by $\epsilon$, and of a near-critical Galton-Watson process. In the first limit, $\epsilon>0$ tends to $0$ and $X(t)=\epsilon M_\epsilon(t)$, where $M_\epsilon(t)$ is the number of particles alive at time $t$. In the second limit, the mean number $\lambda$ of offspring per parent tends to $1$ with the offspring variance $\sigma^2$ fixed, and generation $i$ and generation size $Y(i)$ are scaled by $\alpha t=i\log\lambda$ and $\alpha X(t)=Y(i)\log\lambda/\sigma^2$. The process starts from $X(0)=x_0\ge0$, and $A_\infty(t)$ is the number of individuals at time $0$ that have descendants in the population $X(t)$.

**Theorem.** In these limits, the number $A_\infty(t)$ of time-$0$ ancestors of the population $X(t)$ is $\operatorname{Poisson}(x_0\mu(t))$, each ancestor's family has an independent exponential size with mean $\beta(t)$, and the population is extinct by time $t$ with probability $e^{-x_0\mu(t)}$. Jointly,

$$\mathbb P\bigl(A_\infty(t)=l,\ X(t)\in(x,x+dx)\mid X(0)=x_0\bigr)=\frac{(x_0\mu(t))^l}{l!}e^{-x_0\mu(t)}\frac{x^{l-1}e^{-x/\beta(t)}}{\beta(t)^l(l-1)!}\,dx,\qquad l\ge1.$$

## Depends on

- [Feller diffusion Poisson-gamma transition law](feller-diffusion-poisson-gamma-transition-law.md)
- [Kendall's law of the linear birth–death process](../linear-birth-death-process/prob.md)
- [Generation-size law of a Galton–Watson process](../galton-watson-process/law.md)

## Proof depends on

- [Kendall's law of the linear birth–death process](../linear-birth-death-process/prob.md)
- [Generation-size law of a Galton–Watson process](../galton-watson-process/law.md)

## Sources

- C. J. Burden and R. C. Griffiths, "The Feller diffusion conditioned on a single ancestral founder", Theoretical Population Biology 166 (2025), 1–15, <https://doi.org/10.1016/j.tpb.2025.09.001>. Numbering as in the preprint arXiv:2504.19428v3, <https://arxiv.org/abs/2504.19428v3>: Section 2 (the interpretation of the Poisson-gamma solution from the diffusion limits of birth-death and Galton-Watson processes).
