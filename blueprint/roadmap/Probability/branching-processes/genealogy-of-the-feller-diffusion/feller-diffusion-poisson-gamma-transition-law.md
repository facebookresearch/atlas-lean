# Feller diffusion Poisson-gamma transition law

This page gives the law at a time $t>0$ of the Feller diffusion started from a fixed initial population $x_0$. It covers every value of the drift parameter, so it covers the subcritical, critical and supercritical cases.

The Feller diffusion with parameter $\alpha\in\mathbb R$ has generator

$$\mathcal L=\tfrac12x\frac{\partial^2}{\partial x^2}+\alpha x\frac{\partial}{\partial x},$$

equivalently $dX=\sqrt{X}\,dW+\alpha X\,dt$, where $W$ is a standard Brownian motion. It is subcritical, critical or supercritical as $\alpha<0$, $=0$ or $>0$. Set

$$\mu(t;\alpha)=\frac{2\alpha e^{\alpha t}}{e^{\alpha t}-1},\qquad\beta(t;\alpha)=\frac{e^{\alpha t}-1}{2\alpha}\quad(\alpha\ne0),\qquad\mu(t;0)=\frac2t,\ \beta(t;0)=\frac t2,$$

and write $\mu(t),\beta(t)$ when $\alpha$ is fixed. The law of $X(t)$ given $X(0)=x_0$ is written as a density $f(x_0,x;t)$ in $x\ge0$, so that $f(x_0,x;t)\,dx=\mathbb P(X(t)\in(x,x+dx)\mid X(0)=x_0)$. Here $\delta(x)$ is the Dirac delta function at $x=0$.

**Theorem.** For $x_0\ge0$ and $t>0$ the law of $X(t)$ given $X(0)=x_0$ is the Poisson-gamma mixture

$$f(x_0,x;t)=\delta(x)e^{-x_0\mu(t)}+\sum_{l\ge1}\frac{(x_0\mu(t))^l}{l!}e^{-x_0\mu(t)}\,\frac{x^{l-1}e^{-x/\beta(t)}}{\beta(t)^l(l-1)!},\qquad x\ge0.$$

## Depends on

None.

## Proof depends on

None.

## Proof idea

Solving the forward equation by a Laplace transform in $x$ gives $\mathbb E[e^{-\theta X(t)}\mid X(0)=x_0]=\exp\{-x_0\mu(t)\,\theta\beta(t)/(1+\theta\beta(t))\}$, the transform of a compound Poisson sum of exponentials, which is the mixture above.

## Sources

- C. J. Burden and R. C. Griffiths, "The Feller diffusion conditioned on a single ancestral founder", Theoretical Population Biology 166 (2025), 1–15, <https://doi.org/10.1016/j.tpb.2025.09.001>. Numbering as in the preprint arXiv:2504.19428v3, <https://arxiv.org/abs/2504.19428v3>: Section 2 (the Poisson-gamma solution of the forward equation, with $f_l$, $\mu$ and $\beta$).
