# Normalized boundary Hilbert transform for a planar conductivity

Let $D$ be the unit disk, $S^1=\partial D$, and $ds$ the arclength measure on $S^1$. Use the boundary space $H^{1/2}(S^1)=H^1(D)/H_0^1(D)$, where $H_0^1(D)$ is the closure in $H^1(D)$ of smooth compactly supported functions on $D$. Write $\operatorname{Tr}$ for the Sobolev trace on $S^1$. For a real $\mu\in L^\infty(D)$ with $\|\mu\|_{L^\infty(D)}<1$, put $\sigma=(1-\mu)/(1+\mu)$. Given a real boundary value $a\in H^{1/2}(S^1)$, let $u$ solve the weak conductivity equation for $\sigma$ with trace $a$. Choose its conjugate $v$, with weak derivatives $v_x=-\sigma u_y$ and $v_y=\sigma u_x$, by requiring $\int_{S^1}\operatorname{Tr}v\,ds=0$. Define $\mathcal H_\mu a=\operatorname{Tr}v$. For real $a,b\in H^{1/2}(S^1)$, define the transform on complex boundary values by $\mathcal H_\mu(a+ib)=\mathcal H_\mu a+i\mathcal H_{-\mu}b$. The real-data transform for $-\mu$ is obtained by the same definition with conductivity $\sigma^{-1}$.

## Depends on

- [Weak solvability of the isotropic conductivity Dirichlet problem](conductivity-equation-dirichlet-problem.md)
- [The real-linear Beltrami form of the planar conductivity equation](conductivity-beltrami-reduction.md)

## Proof depends on

None.

## Sources

- K. Astala and L. Päivärinta, "Calderón's inverse conductivity problem in the plane", Ann. of Math. 163(1) (2006), 265–299, doi:10.4007/annals.2006.163.265, §2, (2.6)–(2.7) and the real-linear extension preceding (2.9), pp. 272–273.
