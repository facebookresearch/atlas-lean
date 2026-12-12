# Zero-Temperature String Method Converges to Minimum Energy Paths

The stationary curves of the zero-temperature string method are exactly the minimum energy paths, and when every critical point of the potential is nondegenerate with Morse index at most one, every evolving string converges in Hausdorff distance to a minimum energy path joining its endpoints.

Let $V\in C^2(\mathbb R^d)$ have finitely many critical points, each nondegenerate (invertible Hessian), and compact sublevel sets $\lbrace V\le c\rbrace$ for all $c\in\mathbb R$. A string is a continuous curve $\varphi_0:[0,1]\to\mathbb R^d$ whose endpoints $a=\varphi_0(0)$ and $b=\varphi_0(1)$ are distinct critical points of $V$. Where the curve $\varphi(\cdot,t)$ is differentiable with $\varphi_\alpha\ne0$, put $\hat\tau=\varphi_\alpha/|\varphi_\alpha|$ and $(\nabla V)^\perp=\nabla V-(\nabla V\cdot\hat\tau)\hat\tau$; the string method evolves

$$
\partial_t\varphi(\alpha,t)=-(\nabla V(\varphi))^\perp+\lambda(\alpha,t)\hat\tau(\alpha,t),
$$

where the scalar $\lambda$ only reparametrizes the curve (for instance it is fixed by requiring $|\varphi_\alpha|$ to be constant in $\alpha$). A minimum energy path (MEP) is a curve consisting of finitely many critical points of $V$ joined by heteroclinic orbits of $\dot x=-\nabla V(x)$; for a piecewise $C^1$ curve through finitely many critical points this means $(\nabla V)^\perp=0$ at every point where $\nabla V\ne0$.

(i) For every choice of $\lambda$ the evolving geometric curve is $\Phi_t(\varphi_0([0,1]))$, where $\Phi_t$ is the flow of $\dot x=-\nabla V(x)$; the endpoints stay at $a$ and $b$.

(ii) A piecewise $C^1$ string passing through finitely many critical points is stationary as a geometric curve if and only if it is an MEP.

(iii) If moreover every critical point of $V$ has Morse index $0$ or $1$, then the limit set $\mathcal L$ of the evolving string (all limits of $\varphi(\alpha_n,t_n)$ with $t_n\to\infty$) is a curve made of critical points and heteroclinic orbits containing $a$ and $b$, that is an MEP from $a$ to $b$, and the Hausdorff distance between $\Phi_t(\varphi_0([0,1]))$ and $\mathcal L$ tends to $0$ as $t\to\infty$.

## Context

The string method is one of the two most widely used schemes, with the nudged elastic band, for computing reaction pathways and barriers on molecular potential energy surfaces. The convergence theorem explains why it reliably finds mountain passes between minima separated by index-one saddles, and examples with higher-index saddles show that the index hypothesis cannot simply be dropped.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (i) holds because the normal velocity of the curve is $-(\nabla V)^\perp$ for every $\lambda$, which is also the normal velocity of the curve moved pointwise by the gradient flow, so the two evolutions agree as geometric curves after reparametrization. Part (ii) follows from (i): the curve is invariant under $\Phi_t$ exactly when it is tangent to $\nabla V$ away from critical points. For (iii) one first shows, as for omega-limit sets of trajectories, that the limit set of a compact connected set under the flow is compact, connected and made of critical points and heteroclinic orbits; with finitely many critical points of index at most one only finitely many heteroclinic orbits exist (two leave each index-one saddle), so the connected limit set is a curve, and a tube-of-trajectories argument shows that the string converges to a limit set that is a curve. Prerequisites: Hausdorff convergence of compact sets, omega-limit set theory for gradient flows with compact sublevel sets, the stable manifold theorem at nondegenerate critical points, and the tube construction.

## Sources

- W. E, W. Ren, E. Vanden-Eijnden, String method for the study of rare events, Phys. Rev. B 66 (2002) 052301. [doi:10.1103/PhysRevB.66.052301](https://doi.org/10.1103/PhysRevB.66.052301)
- M. Cameron, R. V. Kohn, E. Vanden-Eijnden, The string method as a dynamical system, J. Nonlinear Sci. 21 (2011) 193-230. [doi:10.1007/s00332-010-9081-y](https://doi.org/10.1007/s00332-010-9081-y)
