# Derivative bound for the single-delay Lyapunov–Krasovskii functional

Let $a,b,c,d,\alpha>0$, $\gamma>1$, and $e,\tau\ge0$. Use the Hill response $f(x)=x^\gamma/(\alpha^\gamma+x^\gamma)$ for $x>0$. Let $G_b,I_b>0$ satisfy $b=G_b(e+aI_b)$ and $df(G_b)=cI_b$. Prescribe $G(t)=G_b$ on $[-\tau,0)$, $G(0)=G_b+G_\Delta>0$, and $I(0)=I_b+I_\Delta G_\Delta>0$, with $G_\Delta,I_\Delta\in\mathbb R$. Suppose $G,I$ are positive and locally absolutely continuous on $[0,\infty)$ and satisfy the discrete single-delay model with the extra elimination term $-eG$ for almost every $t>0$:

$$G'(t)=b-eG(t)-aG(t)I(t),\qquad I'(t)=df(G(t-\tau))-cI(t).$$

For this trajectory and a real weight $u>0$, let $V$ and the coefficients $L,R,K$ be given by the [single-delay Lyapunov–Krasovskii functional](single-delay-lyapunov-functional.md). Set $M_u=\max\{L,Ku\}$, and write $x(t)=G(t)-G_b$ and $y(t)=I(t)-I_b$. For every $t>\tau$,

$$V'(t)\le -R\left(u-\frac{\tau L}{2}\right)x(t)^2+M_u|x(t)|\,|y(t)|-\left(c-\frac{\tau L}{2}(R+2K)\right)y(t)^2.$$

## Depends on

- [Discrete single-delay model of the intravenous glucose tolerance test](discrete-single-delay-model-of-the-ivgtt.md)
- [Hill response function](../../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md)
- [Lyapunov–Krasovskii functional for the single-delay glucose–insulin model](single-delay-lyapunov-functional.md)

## Proof depends on

- [Pointwise bounds for positive single-delay glucose–insulin solutions](single-delay-solution-bounds.md)
- [Bound on the delayed glucose increment times the insulin deviation](single-delay-glucose-increment-bound.md)

## Sources

- J. Li, M. Wang, A. De Gaetano, P. Palumbo and S. Panunzi, "The range of time delay and the global stability of the equilibrium for an IVGTT model", Mathematical Biosciences 235(2) (2012), 128–137, doi:10.1016/j.mbs.2011.11.005; accepted manuscript PMC4332817, Section 3.1, model (1) and its initial conditions; Section 4, proof of Theorem 3, final derivative estimate preceding Remark 2.
