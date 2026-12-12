# Levy-Perdew Correlation Scaling Inequalities

Under uniform scaling $n_\gamma(\mathbf r)=\gamma^3n(\gamma\mathbf r)$, the exact correlation energy satisfies $E_c[n_\gamma]\ge\gamma E_c[n]$ for $\gamma>1$ and $E_c[n_\gamma]\le\gamma E_c[n]$ for $\gamma<1$, strictly when $E_c[n]<0$, and its scaling derivative at $\gamma=1$ yields the correlation kinetic energy.

Let $n$ be as in the exchange scaling law, with $T_s$, the Kohn-Sham determinant $\Phi_n$, $U$ and $E_x$ defined there. For $\alpha\ge0$ let $F^\alpha[n]=\inf\{\langle\Psi|\hat T+\alpha\hat W|\Psi\rangle:\Psi\mapsto n\}$ over antisymmetric $N$-electron wavefunctions with density $n$, and define the coupling-$\alpha$ correlation energy $E^\alpha_c[n]=F^\alpha[n]-T_s[n]-\alpha\big(U[n]+E_x[n]\big)$, so $E_c[n]=E^1_c[n]$. Assume $\Phi_n$ also minimizes $\langle\Psi|\hat T|\Psi\rangle$ over all antisymmetric $\Psi\mapsto n$ (true when $n$ is the density of a nondegenerate noninteracting ground state), so $E^0_c[n]=0$.

**Theorem.** (a) For all $\gamma>0$, $E_c[n_\gamma]=\gamma^2E^{1/\gamma}_c[n]$. (b) If $\gamma>1$ then $E_c[n_\gamma]\ge\gamma E_c[n]$, and if $0<\gamma<1$ then $E_c[n_\gamma]\le\gamma E_c[n]$. (c) Suppose in addition that $\alpha\mapsto E^\alpha_c[n]$ is right-differentiable at $0$ with derivative $0$ and that $E_c[n]<0$; then both inequalities in (b) are strict for $\gamma\ne1$. (d) Let $\Psi_1$ be a minimizer for $F^1[n]$, put $T[n]=\langle\Psi_1|\hat T|\Psi_1\rangle$ and $T_c[n]=T[n]-T_s[n]$, and assume $\alpha\mapsto F^\alpha[n]$ is differentiable at $\alpha=1$. Then

$$
T_c[n]=-E_c[n]+\frac{d}{d\gamma}E_c[n_\gamma]\Big|_{\gamma=1}.
$$

## Context

These inequalities and the derivative identity are exact constraints on the correlation functional; they express that correlation weakens relative to exchange in the high-density limit and quantify the kinetic part of correlation. They are routinely imposed in nonempirical functional construction.

## Depends on

- [Levy-Perdew Exchange Uniform-Scaling Law](levy-perdew-exchange-scaling.md)

## Proof depends on

- [Levy-Perdew Exchange Uniform-Scaling Law](levy-perdew-exchange-scaling.md)

## Expansion

Dilation gives $F^1[n_\gamma]=\gamma^2F^{1/\gamma}[n]$, and with the exchange scaling law ($T_s$ of degree two, $U$ and $E_x$ of degree one) this yields (a). As an infimum of affine functions, $\alpha\mapsto F^\alpha[n]$ is concave, so $f(\alpha)=E^\alpha_c[n]$ is concave with $f(0)=0$, hence $f(\alpha)/\alpha$ is nonincreasing on $(0,\infty)$; (a) gives $E_c[n_\gamma]=\gamma f(1/\gamma)/(1/\gamma)$, from which (b) follows. For (c), equality of chord slopes from $0$ forces $f$ to be linear on the larger interval, and slope $f'(0^+)=0$ would make $f(1)=0$. For (d), Hellmann-Feynman at $\alpha=1$ gives $f'(1)=\langle\Psi_1|\hat W|\Psi_1\rangle-\langle\Phi_n|\hat W|\Phi_n\rangle=E_c-T_c$, and differentiating (a) gives $2E_c-f'(1)=E_c+T_c$. Prerequisites are concavity and one-sided derivatives of infima of affine families and the dilation identities.

## Sources

- M. Levy and J. P. Perdew, Hellmann-Feynman, virial, and scaling requisites for the exact universal density functionals, Phys. Rev. A 32 (1985) 2010-2021. [doi:10.1103/PhysRevA.32.2010](https://doi.org/10.1103/PhysRevA.32.2010)
