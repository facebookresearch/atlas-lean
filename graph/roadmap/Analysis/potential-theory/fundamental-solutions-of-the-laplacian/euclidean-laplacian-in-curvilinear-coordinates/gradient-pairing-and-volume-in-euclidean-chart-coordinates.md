# Gradient pairing and volume in Euclidean chart coordinates

Let $s,t\subseteq\mathbb R^n$, $n\ge1$, be open, and let $\Phi$ be smooth and injective on $s$ with $\Phi(s)=t$ and $\det D\Phi(q)\ne0$ for every $q\in s$ (so $\Phi$ is a diffeomorphism of $s$ onto $t$); write $x=\Phi(q)$. Write $J=D\Phi$, $g_{jk}=\partial_j\Phi\cdot\partial_k\Phi$, $(g^{jk})=(g_{jk})^{-1}$ and $w=\sqrt{\det(g_{jk})}$. For real functions $u,v$ differentiable on $t$ let $U=u\circ\Phi$, $V=v\circ\Phi$. The Euclidean gradient pairing and volume element have the coordinate expressions

$$(\nabla u\cdot\nabla v)\circ\Phi=\sum_{j,k=1}^n g^{jk}\,\partial_j U\,\partial_k V,\qquad dx=w\,dq.$$

The pairing identity holds at every $q\in s$, and $dx=w\,dq$ means $\int_t f\,dx=\int_s f(\Phi(q))\,w(q)\,dq$ for every real function $f$, both integrals being $0$ when the integrand is not integrable.

## Remarks

The source's claims beyond the statement above. The source writes the volume element as $|\det(g_{jk})|^{1/2}\,dq^1\cdots dq^n$ and derives from these expressions, by integration by parts, the [Divergence form of the Euclidean Laplacian in a chart](divergence-form-of-the-euclidean-laplacian-in-a-chart.md) (Ivrii, 2021, §6.3.3, (6.3.9), p. 223). In polar coordinates it gives $ds^2=dr^2+r^2\,d\theta^2$, $dA=r\,dr\,d\theta$ and $\nabla u\cdot\nabla v=u_rv_r+r^{-2}u_\theta v_\theta$, and it notes that gradients transform as covectors, $\nabla u'=(Q^T)^{-1}\nabla u$ when $ds'=Q\,ds$ (Ivrii, 2021, §6.3.1, (6.3.5)–(6.3.6), p. 220).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=233), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.3.3, length element and dual metric (6.3.5)″–(6.3.6)″ and the volume element just before (6.3.9), p. 223; transformation of gradient components in §6.3.1, p. 220.
