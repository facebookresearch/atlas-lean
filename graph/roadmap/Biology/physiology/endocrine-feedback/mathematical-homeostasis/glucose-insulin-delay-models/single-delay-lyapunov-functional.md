# Lyapunov–Krasovskii functional for the single-delay glucose–insulin model

Let $a,b,c,d,\alpha>0$, $\gamma>1$, and $e,\tau\ge0$. Use the Hill response $f(x)=x^\gamma/(\alpha^\gamma+x^\gamma)$ for $x>0$. Let $G_b,I_b>0$ satisfy $b=G_b(e+aI_b)$ and $df(G_b)=cI_b$. Prescribe $G(t)=G_b$ on $[-\tau,0)$, $G(0)=G_b+G_\Delta>0$, and $I(0)=I_b+I_\Delta G_\Delta>0$, with $G_\Delta,I_\Delta\in\mathbb R$. Take positive, locally absolutely continuous functions $G,I$ on $[0,\infty)$ satisfying the discrete single-delay model with the extra elimination term $-eG$ for almost every $t>0$:

$$G'(t)=b-eG(t)-aG(t)I(t),\qquad I'(t)=df(G(t-\tau))-cI(t).$$

For this trajectory define the constants in order by

$$M_I=\max\{I(0),d/c\},\qquad m_G=\min\{G(0),b/(e+aM_I)\},$$

$$m_I=\min\{I(0),df(m_G)/c\},\qquad M_G=\max\{G(0),b/(e+am_I)\}.$$

Fix a real weight $u>0$. Set $R=e+aI_b$ and $K=aM_G$, and use the maximal slope of $df$ on $(0,\infty)$ as the coefficient $L$:

$$L=d\frac{(\gamma+1)^2}{4\gamma\alpha}\left(\frac{\gamma-1}{\gamma+1}\right)^{(\gamma-1)/\gamma}.$$

For $t\ge\tau$, define $V(t)=W(t)+U(t)$ by

$$W(t)=\frac{u}{2}(G(t)-G_b)^2+\frac12(I(t)-I_b)^2$$

and

$$U(t)=\frac{RL}{2}\int_{t-\tau}^t\int_z^t(G(s)-G_b)^2\,ds\,dz+\frac{KL}{2}\int_{t-\tau}^t\int_z^t(I(s)-I_b)^2\,ds\,dz.$$

When $\tau=0$, the history term $U(t)$ is zero.

## Depends on

- [Discrete single-delay model of the intravenous glucose tolerance test](discrete-single-delay-model-of-the-ivgtt.md)
- [Hill response function](../../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md)

## Proof depends on

None.

## Sources

- J. Li, M. Wang, A. De Gaetano, P. Palumbo and S. Panunzi, "The range of time delay and the global stability of the equilibrium for an IVGTT model", Mathematical Biosciences 235(2) (2012), 128–137, doi:10.1016/j.mbs.2011.11.005; accepted manuscript PMC4332817, Section 3.1, model (1) and its initial conditions; Section 4, constants in Lemma 2, (7)–(8), and proof of Theorem 3, (11)–(12) and the definition of V immediately following them.
