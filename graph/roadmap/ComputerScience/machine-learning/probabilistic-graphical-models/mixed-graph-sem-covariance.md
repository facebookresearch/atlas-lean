# Covariance parametrization of a mixed-graph linear structural equation model

Let $m\ge 1$ be an integer and let $G=(V,D,B)$ be a mixed graph on $V=\{1,\ldots,m\}$. The directed edge set $D$ is a set of ordered pairs of distinct vertices, written $u\to v$. The bidirected edge set $B$ is a symmetric relation on distinct vertices, written $u\leftrightarrow v$. A directed and a bidirected edge may join the same pair, and directed cycles are allowed. Let $\Theta_G$ consist of pairs of real $m\times m$ matrices $(\Lambda,\Omega)$ such that $\Lambda_{uv}=0$ whenever $u\to v$ is absent, $I-\Lambda$ is invertible, and $\Omega$ is symmetric positive definite with $\Omega_{uv}=0$ whenever $u\ne v$ and $u\leftrightarrow v$ is absent. Here $I$ is the identity, and positive definiteness means $x^T\Omega x>0$ for every nonzero $x\in\mathbb R^m$. The covariance parametrization sends $\Theta_G$ into the real symmetric positive definite matrices by

$$
\phi_G(\Lambda,\Omega)=(I-\Lambda)^{-T}\Omega(I-\Lambda)^{-1}.
$$

The exponent $-T$ means the transpose of the inverse.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Foygel, J. Draisma, and M. Drton, "Half-trek criterion for generic identifiability of linear structural equation models", Annals of Statistics 40 (2012), 1682–1713, doi:10.1214/12-AOS1012, Section 1, Definition 1 and equation (1.5).
