# Virial Theorem for the Exchange-Correlation Functional

For the exact functionals, the exchange energy equals $-\int n\,\mathbf r\cdot\nabla v_x$, and the exchange-correlation energy plus the correlation kinetic energy equals $-\int n\,\mathbf r\cdot\nabla v_{xc}$, consequences of uniform-scaling homogeneity.

Let $n$ satisfy the hypotheses of the correlation scaling inequalities, with $E_x$, $E_c$, $E_{xc}=E_x+E_c$ and $T_c$ as defined there, and $n_\gamma(\mathbf r)=\gamma^3n(\gamma\mathbf r)$. Assume: $n$ is continuously differentiable; $E_x$ and $E_{xc}$ are differentiable at $n$ along the scaling curve $\gamma\mapsto n_\gamma$ in the sense that

$$
\frac{d}{d\gamma}E_{x}[n_\gamma]\Big|_{\gamma=1}=\int v_x(\mathbf r)\,\frac{\partial n_\gamma(\mathbf r)}{\partial\gamma}\Big|_{\gamma=1}d\mathbf r
$$

for a continuously differentiable potential $v_x$, and likewise for $E_{xc}$ with $v_{xc}$; the integrals $\int n\,|v_x|$, $\int n\,|\mathbf r\cdot\nabla v_x|$, $\int n\,|v_{xc}|$ and $\int n\,|\mathbf r\cdot\nabla v_{xc}|$ are finite; and the boundary terms $R\oint_{|\mathbf r|=R}n\,|v_x|\,dS$ and $R\oint_{|\mathbf r|=R}n\,|v_{xc}|\,dS$ tend to $0$ as $R\to\infty$. Assume also that $\gamma\mapsto E_c[n_\gamma]$ is differentiable at $\gamma=1$ with the derivative identity of the correlation scaling page.

**Theorem.**

$$
E_x[n]=-\int n(\mathbf r)\,\mathbf r\cdot\nabla v_x(\mathbf r)\,d\mathbf r,\qquad E_{xc}[n]+T_c[n]=-\int n(\mathbf r)\,\mathbf r\cdot\nabla v_{xc}(\mathbf r)\,d\mathbf r.
$$

## Context

These identities, the density-functional analogues of the quantum virial theorem, give exact tests that any approximate exchange or exchange-correlation potential can be checked against, and they tie the potential to the energy without knowing the functional explicitly.

## Depends on

- [Levy-Perdew Exchange Uniform-Scaling Law](levy-perdew-exchange-scaling.md)
- [Levy-Perdew Correlation Scaling Inequalities](levy-perdew-correlation-scaling.md)

## Proof depends on

- [Levy-Perdew Exchange Uniform-Scaling Law](levy-perdew-exchange-scaling.md)
- [Levy-Perdew Correlation Scaling Inequalities](levy-perdew-correlation-scaling.md)

## Expansion

From $n_\gamma(\mathbf r)=\gamma^3n(\gamma\mathbf r)$ one gets $\partial_\gamma n_\gamma|_{\gamma=1}=3n+\mathbf r\cdot\nabla n=\nabla\cdot(\mathbf r\,n)$. The exchange law gives $\frac{d}{d\gamma}E_x[n_\gamma]|_{1}=E_x[n]$, while the chain rule gives $\int v_x\nabla\cdot(\mathbf r\,n)=-\int n\,\mathbf r\cdot\nabla v_x$ after integrating by parts on balls of radius $R$ and letting $R\to\infty$, the boundary term vanishing by hypothesis. For exchange-correlation, the correlation scaling page gives $\frac{d}{d\gamma}E_c[n_\gamma]|_1=E_c+T_c$, so $\frac{d}{d\gamma}E_{xc}[n_\gamma]|_1=E_{xc}+T_c$, and the same integration by parts concludes. Prerequisites are a Gateaux-derivative notion for density functionals along smooth curves, the divergence theorem on balls with decay conditions, and the scaling identities.

## Sources

- M. Levy and J. P. Perdew, Hellmann-Feynman, virial, and scaling requisites for the exact universal density functionals, Phys. Rev. A 32 (1985) 2010-2021. [doi:10.1103/PhysRevA.32.2010](https://doi.org/10.1103/PhysRevA.32.2010)
