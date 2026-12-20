# A parallelogram and diffusivity from retained heat

Let $P$ be a nondegenerate parallelogram in the Euclidean plane. Heat evolves on the **entire plane**, with initial temperature $\mathbf1_P$ and unknown constant diffusivity $\kappa>0$. At each observation time the only reading is the unnormalized heat $H(t)=\int_P u(x,t)\,dx$ retained in the original set. No condition is imposed on its edges: heat may leave and return. Values at any positive sequence tending to zero determine $\kappa$ and the parallelogram up to Euclidean isometry, including reflection.

## Depends on

- [Fundamental solution of the heat equation](../heat-kernel.md): at time $t$ a whole-plane heat displacement $Z$ has density $(4\pi\kappa t)^{-1}\exp(-|z|^2/(4\kappa t))$; hence it is a centered Gaussian with covariance $2\kappa t I$. The observation retains ordinary Euclidean area, not area normalized to one.

## Proof depends on

- [Short-time heat convolution for data of Gaussian growth](short-time-heat-convolution-for-gaussian-growth-data.md): the temperature is the Gaussian convolution of the bounded indicator $\mathbf1_P$.

## Expansion

A good expansion links pages for:

- The retained heat as an expected overlap: $H(t)=\mathbb E|P\cap(P+Z)|$ for a centered Gaussian $Z$ with covariance $2\kappa tI$.
- The small-time expansion $H(t)=A-B\sqrt t+Ct+R(t)$ for a parallelogram with side lengths $a\ge b$, smaller angle $\theta$ and area $A$, with $B=2\sqrt{\kappa/\pi}\,(a+b)$ and $C=(4\kappa/\pi)\big(1+(\pi/2-\theta)\cot\theta\big)$.
- The exponential rate of the remainder: $R(t)>0$ for small $t$, and $-t\log R(t)\to(b\sin\theta)^2/(4\kappa)$.
- The planar Gaussian tail integral $\mathbb E\big[(1+|Z|^2)\mathbf1_{|Z|\ge l}\big]=(1+l^2+4\kappa t)e^{-l^2/(4\kappa t)}$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=121), University of Toronto APM346, PDF © 2026 (read 11 December 2026), §3.2.4, (3.2.18), (3.2.20), (3.2.22) and (3.2.24), printed p. 111, for the planar heat equation, convolution and product Gaussian kernel. The main result is derived here.
