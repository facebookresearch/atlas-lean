# Locally circular nanotraps on the unit sphere

Fix an integer $N\ge 1$ and distinct points $y_1,\ldots,y_N$ on the unit sphere $S^2$ in $\mathbb R^3$.
Write $y_k=y(\theta_k,\phi_k)$ in spherical coordinates, where

$$
y(\theta,\phi)=(\sin\theta\cos\phi,\sin\theta\sin\phi,\cos\theta).
$$

Use centers with $0<\theta_k<\pi$ and a local branch of longitude $\phi$ about each $\phi_k$.
Fix $a_k>0$ for $1\le k\le N$. For a common scale $\sigma>0$, the **nanotrap** of radius
$\sigma a_k$ at $y_k$ is the patch

$$
P_k=\left\{y(\theta,\phi):
(\theta-\theta_k)^2+\sin^2\theta_k\,(\phi-\phi_k)^2\le \sigma^2 a_k^2\right\}.
$$

Take $\sigma$ small enough that each coordinate ellipse, including its interior, lies in its chosen chart
and the patches are pairwise disjoint. The **absorbing part** $\Gamma_a$ includes the rims of the patches;
the **reflecting part** $\Gamma_r$ is the rest of the sphere:

$$
\Gamma_a=\bigcup_{k=1}^N P_k,\qquad \Gamma_r=S^2\setminus\Gamma_a.
$$

## Depends on

- [Real $n$-space with the Euclidean norm](../../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md) for $n=3$.

## Proof depends on

None.

## Sources

- A. E. Lindsay, A. J. Bernoff and M. J. Ward, [First Passage Statistics for the Capture of a Brownian Particle by a Structured Spherical Target with Multiple Surface Traps](https://academicweb.nd.edu/~alindsa1/Publications/SphereFinal.pdf#page=4), *Multiscale Modeling & Simulation* 15 (2017), 74–109, §1, after (1.1b) on p. 75 and (1.6) with the preceding paragraph on pp. 76–77; §3, local coordinates (3.2) on p. 82.
