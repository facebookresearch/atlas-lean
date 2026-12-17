# Pointwise bounds for positive single-delay glucose–insulin solutions

Let $a,b,c,d,\alpha,\gamma>0$ and $e,\tau\ge0$. Let $f(x)=x^\gamma/(\alpha^\gamma+x^\gamma)$ for $x>0$ be the Hill response. Let $G_b,I_b>0$ satisfy $b=G_b(e+aI_b)$ and $df(G_b)=cI_b$. Prescribe $G(t)=G_b$ on $[-\tau,0)$, $G(0)=G_b+G_\Delta>0$, and $I(0)=I_b+I_\Delta G_\Delta>0$, with $G_\Delta,I_\Delta\in\mathbb R$. Suppose $G$ and $I$ are positive and locally absolutely continuous on $[0,\infty)$ and satisfy the discrete single-delay model with the extra elimination term $-eG$ for almost every $t>0$:

$$G'(t)=b-eG(t)-aG(t)I(t),\qquad I'(t)=df(G(t-\tau))-cI(t).$$

Define the constants in order by

$$M_I=\max\{I(0),d/c\},\quad k_1=e+aM_I,\quad m_G=\min\{G(0),b/k_1\},\quad k_2=df(m_G),$$

$$m_I=\min\{I(0),k_2/c\},\quad k_3=e+am_I,\quad M_G=\max\{G(0),b/k_3\}.$$

For every $t\ge0$, one has $m_G\le G(t)\le M_G$ and $m_I\le I(t)\le M_I$.

## Depends on

- [Discrete single-delay model of the intravenous glucose tolerance test](discrete-single-delay-model-of-the-ivgtt.md)
- [Hill response function](../../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md)

## Proof depends on

None.

## Sources

- J. Li, M. Wang, A. De Gaetano, P. Palumbo and S. Panunzi, "The range of time delay and the global stability of the equilibrium for an IVGTT model", Mathematical Biosciences 235(2) (2012), 128–137, doi:10.1016/j.mbs.2011.11.005; accepted manuscript PMC4332817, Section 3.1, model (1) and its initial conditions; Section 4, Lemma 2.
