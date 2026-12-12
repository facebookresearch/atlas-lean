# Gentlest Ascent Dynamics Has Index-1 Saddles as Stable Fixed Points

The fixed points of gentlest ascent dynamics are pairs of a critical point and a Hessian eigenvector there, and such a fixed point is linearly stable exactly when the critical point is a nondegenerate index-one saddle and the vector spans its unstable direction.

Let $V\in C^3(\mathbb R^d)$, $d\ge2$, and write $H(x)=\nabla^2V(x)$. Gentlest ascent dynamics (GAD) is the system on $\mathbb R^d\times(\mathbb R^d\setminus\lbrace0\rbrace)$

$$
\dot x=-\nabla V(x)+2\frac{\nabla V(x)\cdot v}{v\cdot v}v,\qquad \dot v=-H(x)v+\frac{v\cdot H(x)v}{v\cdot v}v .
$$

(i) $|v(t)|$ is constant along solutions, so $\mathbb R^d\times S^{d-1}$ is invariant.

(ii) $(x^\star,v^\star)$ is a fixed point if and only if $\nabla V(x^\star)=0$ and $H(x^\star)v^\star=\mu v^\star$ for some $\mu\in\mathbb R$.

(iii) Let $(x^\star,v^\star)$ be a fixed point with $|v^\star|=1$, let $\mu$ be its eigenvalue and let $\lambda_2,\dots,\lambda_d$ be the remaining eigenvalues of $H(x^\star)$, counted with multiplicity, for eigenvectors orthogonal to $v^\star$. The linearization of GAD restricted to $\mathbb R^d\times S^{d-1}$ at $(x^\star,v^\star)$ has eigenvalues

$$
\mu,\quad -\lambda_2,\dots,-\lambda_d,\quad -(\lambda_2-\mu),\dots,-(\lambda_d-\mu).
$$

Consequently all of them have negative real part if and only if $H(x^\star)$ has exactly one negative eigenvalue, has no zero eigenvalue, and $v^\star$ spans the eigenspace of the negative eigenvalue; that is, if and only if $x^\star$ is a nondegenerate index-one saddle and $v^\star$ is its unstable direction. In particular GAD converges locally exponentially to such pairs, and no local minimum or higher-index saddle is a linearly stable fixed point.

## Context

Gentlest ascent dynamics is a continuous-time model of eigenvector-following and dimer-type saddle searches, which locate transition states on molecular potential energy surfaces without a final state. The theorem explains why it converges to index-one saddles rather than to minima or higher-index critical points.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (i) is the computation $\tfrac{d}{dt}|v|^2=2v\cdot\dot v=-2v\cdot Hv+2v\cdot Hv=0$. For (ii), $\dot v=0$ with $v\ne0$ says $v$ is an eigenvector, and taking the inner product of $\dot x=0$ with $v$ gives $\nabla V\cdot v=2\nabla V\cdot v$, hence $\nabla V\cdot v=0$ and then $\nabla V=0$. For (iii), at a fixed point the $x$-equation has derivative $-(I-2v^\star v^{\star\mathsf T})H$ in $x$ and zero derivative in $v$ (because $\nabla V(x^\star)=0$), so the Jacobian is block lower triangular; the $x$-block is diagonal in an eigenbasis of $H$ containing $v^\star$, giving $\mu$ and $-\lambda_j$, and the $v$-block on the tangent space $v^{\star\perp}$ of the sphere is $-(H-\mu I)$, giving $-(\lambda_j-\mu)$. The stability criterion follows by reading off signs, since $\mu<0<\lambda_j$ for all $j$ forces $\lambda_j-\mu>0$. Prerequisites: linearization of vector fields on embedded submanifolds, spectra of block triangular operators, and the spectral theorem for symmetric matrices.

## Sources

- W. E, X. Zhou, The gentlest ascent dynamics, Nonlinearity 24 (2011) 1831-1842. [doi:10.1088/0951-7715/24/6/008](https://doi.org/10.1088/0951-7715/24/6/008)
