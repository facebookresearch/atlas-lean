# Bound on the delayed glucose increment times the insulin deviation

Let $a,b,c,d,\alpha,\gamma>0$ and $e,\tau\ge0$. Use the Hill response $f(x)=x^\gamma/(\alpha^\gamma+x^\gamma)$ for $x>0$. Let $G_b,I_b>0$ satisfy $b=G_b(e+aI_b)$ and $df(G_b)=cI_b$. Prescribe $G(t)=G_b$ on $[-\tau,0)$, $G(0)=G_b+G_\Delta>0$, and $I(0)=I_b+I_\Delta G_\Delta>0$, with $G_\Delta,I_\Delta\in\mathbb R$. Suppose $G,I$ are positive and locally absolutely continuous on $[0,\infty)$ and satisfy the discrete single-delay model with the extra elimination term $-eG$ for almost every $t>0$:

$$G'(t)=b-eG(t)-aG(t)I(t),\qquad I'(t)=df(G(t-\tau))-cI(t).$$

Define the constants in order by

$$M_I=\max\{I(0),d/c\},\qquad m_G=\min\{G(0),b/(e+aM_I)\},$$

$$m_I=\min\{I(0),df(m_G)/c\},\qquad M_G=\max\{G(0),b/(e+am_I)\}.$$

Set $R=e+aI_b$ and $K=aM_G$, and write $x(s)=G(s)-G_b$ and $y(s)=I(s)-I_b$ for $s\ge0$. For every $t\ge\tau$,

$$\left|y(t)\bigl(G(t)-G(t-\tau)\bigr)\right|\le\frac12\left[R\int_{t-\tau}^t x(s)^2\,ds+K\int_{t-\tau}^t y(s)^2\,ds+\tau(R+K)y(t)^2\right].$$

## Depends on

- [Discrete single-delay model of the intravenous glucose tolerance test](discrete-single-delay-model-of-the-ivgtt.md)
- [Hill response function](../../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md)

## Proof depends on

- [Pointwise bounds for positive single-delay glucose–insulin solutions](single-delay-solution-bounds.md)

## Sources

- J. Li, M. Wang, A. De Gaetano, P. Palumbo and S. Panunzi, "The range of time delay and the global stability of the equilibrium for an IVGTT model", Mathematical Biosciences 235(2) (2012), 128–137, doi:10.1016/j.mbs.2011.11.005; accepted manuscript PMC4332817, Section 3.1, model (1) and its initial conditions; Section 4, constants in Lemma 2 and (8), and proof of Theorem 3, delayed-increment estimate preceding the derivative calculation for W.
