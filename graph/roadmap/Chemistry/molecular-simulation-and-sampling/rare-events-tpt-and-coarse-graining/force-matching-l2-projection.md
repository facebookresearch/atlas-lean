# Multiscale Coarse-Graining Force Matching as L^2 Projection

For a linear coarse-graining map satisfying the consistency conditions, the force-matching functional is minimized by the conditional expectation of the mapped atomistic force, which equals the many-body mean force, and over a linear basis the minimizer is the $L^2$ projection of that mean force.

Let $u\in C^1(\mathbb R^{3n})$ with $Z=\int e^{-\beta u}dr<\infty$ and $\int(1+|\nabla u|^2)e^{-\beta u}dr<\infty$, let $r=(r_1,\dots,r_n)$ have density $Z^{-1}e^{-\beta u}$, and let $f_i=-\nabla_{r_i}u$. A linear map $M$ defines sites $R_I=\sum_ic_{Ii}r_i$, $I=1,\dots,N$; assume the sets $\mathcal I_I=\lbrace i:c_{Ii}\ne0\rbrace$ are nonempty and pairwise disjoint and $\sum_{i\in\mathcal I_I}c_{Ii}=1$. The mapped force is $f_M(r)=(f_I^M)_I$ with $f_I^M=\sum_{i\in\mathcal I_I}f_i$. Assume the density $p_R$ of $R=Mr$ is positive and $C^1$ on $\mathbb R^{3N}$, and let $U_{\mathrm{PMF}}=-\beta^{-1}\log p_R$ be the many-body potential of mean force. For measurable $F:\mathbb R^{3N}\to\mathbb R^{3N}$ with $\mathbb E|F(R)|^2<\infty$ put $\chi^2[F]=\mathbb E|f_M(r)-F(Mr)|^2$.

(i) For almost every $R$,

$$
F^\star(R):=\mathbb E[f_M(r)\mid Mr=R]=-\nabla U_{\mathrm{PMF}}(R).
$$

(ii) For every admissible $F$, $\chi^2[F]=\chi^2[F^\star]+\mathbb E|F^\star(R)-F(R)|^2$; hence $F^\star$ is the unique minimizer of $\chi^2$ up to $p_R$-null sets.

(iii) Let $G_1,\dots,G_K:\mathbb R^{3N}\to\mathbb R^{3N}$ be square integrable under $p_R$ with positive definite Gram matrix $\mathsf G_{kl}=\mathbb E[G_k(R)\cdot G_l(R)]$. Over $F_\theta=\sum_k\theta_kG_k$, the unique minimizer of $\chi^2$ is $\theta^\star=\mathsf G^{-1}b$ with $b_k=\mathbb E[G_k(R)\cdot f_M(r)]=\mathbb E[G_k(R)\cdot F^\star(R)]$, so $F_{\theta^\star}$ is the orthogonal projection of $-\nabla U_{\mathrm{PMF}}$ onto $\mathrm{span}(G_k)$ in $L^2(p_R)$.

## Context

Force matching, or multiscale coarse-graining, is one of the main bottom-up routes to coarse-grained molecular models and to machine-learned coarse-grained force fields. The theorem shows that it targets the exact many-body potential of mean force, so model error is purely a basis projection error.

## Depends on

None.

## Proof depends on

None.

## Expansion

For (i), translating all atoms of $\mathcal I_I$ by a vector $a$ shifts $R_I$ by $a$ (because the weights sum to one) and leaves the other sites unchanged (because the sets are disjoint); differentiating $p_R(R+ae_I)=Z^{-1}\int\delta(Mr-R)e^{-\beta u(r+a\mathbf 1_{\mathcal I_I})}dr$ at $a=0$, justified weakly using the integrability of $|\nabla u|e^{-\beta u}$, gives $\nabla_{R_I}p_R=\beta p_R\mathbb E[f_I^M\mid R]$, which is (i). Part (ii) is the Pythagorean identity for the conditional expectation, the orthogonal projection of $L^2$ onto $\sigma(Mr)$-measurable functions. Part (iii) follows from (ii) by minimizing the quadratic form $\theta^{\mathsf T}\mathsf G\theta-2\theta^{\mathsf T}b$, whose normal equations are those of orthogonal projection, using $\mathbb E[G_k(R)\cdot f_M]=\mathbb E[G_k(R)\cdot F^\star(R)]$ by the tower property. Prerequisites: disintegration of measures along linear maps, weak differentiation under the integral, and conditional expectation as an $L^2$ projection.

## Sources

- W. G. Noid, J.-W. Chu, G. S. Ayton, V. Krishna, S. Izvekov, G. A. Voth, A. Das, H. C. Andersen, The multiscale coarse-graining method. I. A rigorous bridge between atomistic and coarse-grained models, J. Chem. Phys. 128 (2008) 244114. [doi:10.1063/1.2938860](https://doi.org/10.1063/1.2938860)
- S. Izvekov, G. A. Voth, A multiscale coarse-graining method for biomolecular systems, J. Phys. Chem. B 109 (2005) 2469-2473. [doi:10.1021/jp044629q](https://doi.org/10.1021/jp044629q)
