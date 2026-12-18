# Climbing-Image Nudged Elastic Band Converges to the Saddle Point

Stationary nudged elastic band configurations are exactly the equally spaced bands whose images have no force component normal to the band, a condition independent of the spring constant, and the climbing-image force vanishes exactly at critical points, with index-one saddles stable for the climbing dynamics.

Let $V\in C^2(\mathbb R^d)$ and $N\ge2$. A band is a sequence $x_0,\dots,x_N\in\mathbb R^d$ with fixed endpoints $x_0,x_N$ and consecutive images distinct. For each interior image $1\le i\le N-1$ let $\tau_i$ be a unit tangent vector computed from the neighbouring images (for example by the improved upwind tangent rule), and let $k>0$ be a spring constant. The nudged elastic band force on image $i$ is

$$
F_i=-\big(I-\tau_i\tau_i^{\mathsf T}\big)\nabla V(x_i)+k\big(|x_{i+1}-x_i|-|x_i-x_{i-1}|\big)\tau_i .
$$

(i) $F_i=0$ for all $1\le i\le N-1$ if and only if $\nabla V(x_i)$ is parallel to $\tau_i$ for every interior $i$ and $|x_{i+1}-x_i|=|x_i-x_{i-1}|$ for every interior $i$. In particular the set of stationary bands is the same for every $k>0$.

(ii) For any unit vector $\tau$, the climbing-image force $F^{\mathrm{ci}}(x,\tau)=-\nabla V(x)+2(\nabla V(x)\cdot\tau)\tau$ vanishes if and only if $\nabla V(x)=0$. Hence if one interior image $i^\star$ moves under $F^{\mathrm{ci}}(x_{i^\star},\tau_{i^\star})$ and the others under $F_i$, then in every stationary band $x_{i^\star}$ is a critical point of $V$, every other interior image satisfies the condition of (i), and the spacing is constant on each of the two sub-bands $x_0,\dots,x_{i^\star}$ and $x_{i^\star},\dots,x_N$.

(iii) Let $x^\star$ be a nondegenerate critical point of $V$ with Hessian $H$, and let $e$ be a fixed unit vector. If $x^\star$ is an index-one saddle and $He=\lambda_1e$ with $\lambda_1<0$, then $x^\star$ is a linearly stable equilibrium of $\dot x=F^{\mathrm{ci}}(x,e)$, with linearization eigenvalues $\lambda_1$ and $-\lambda_j$ for the positive eigenvalues $\lambda_j$ of $H$. If $x^\star$ is a local minimum, it is a linearly unstable equilibrium of $\dot x=F^{\mathrm{ci}}(x,e)$ for every unit vector $e$.

## Context

The nudged elastic band with a climbing image is the standard method for locating transition states and barriers in computational chemistry and materials science. The projection of forces decouples the discretization springs from the physics, and the climbing image inverts the force along the band so that the highest image is driven to the saddle point.

## Depends on

None.

## Proof depends on

None.

## Expansion

For (i), the two terms of $F_i$ are orthogonal, one normal to $\tau_i$ and one along it, so $F_i=0$ iff both vanish, which gives the parallelism and the equal spacing; the spacing conditions do not involve $k$ once $k>0$. For (ii), taking the inner product of $F^{\mathrm{ci}}=0$ with $\tau$ gives $\nabla V\cdot\tau=2\nabla V\cdot\tau$, hence $\nabla V\cdot\tau=0$ and then $\nabla V=0$. For (iii), the linearization at $x^\star$ is $-(I-2ee^{\mathsf T})H$; when $e$ is an eigenvector the reflection commutes with $H$ and the eigenvalues are explicit, while at a minimum $(I-2ee^{\mathsf T})H$ is similar to $H^{1/2}(I-2ee^{\mathsf T})H^{1/2}$, which by Sylvester's law of inertia has exactly one negative eigenvalue, so the linearization has a positive eigenvalue. Prerequisites: linearization of smooth vector fields at equilibria, Sylvester's law of inertia, and spectral facts for Householder reflections.

## Sources

- G. Henkelman, B. P. Uberuaga, H. Jonsson, A climbing image nudged elastic band method for finding saddle points and minimum energy paths, J. Chem. Phys. 113 (2000) 9901-9904. [doi:10.1063/1.1329672](https://doi.org/10.1063/1.1329672)
- G. Henkelman, H. Jonsson, Improved tangent estimate in the nudged elastic band method for finding minimum energy paths and saddle points, J. Chem. Phys. 113 (2000) 9978-9985. [doi:10.1063/1.1323224](https://doi.org/10.1063/1.1323224)
