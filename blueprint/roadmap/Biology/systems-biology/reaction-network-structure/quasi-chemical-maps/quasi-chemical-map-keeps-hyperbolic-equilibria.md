# Quasi-chemical map keeps hyperbolic equilibria

This page asks what becomes of a hyperbolic equilibrium of a polynomial dynamical system under the quasi-chemical map: whether the resulting chemical dynamical system has a matching equilibrium, where it lies, and how its eigenvalues compare with the original ones.

**Setting.** Consider the polynomial dynamical system $\dot y_i=f_i(\mathbf y)$, $i=1,\dots,N$, with state $\mathbf y=(y_1,\dots,y_N)^\top\in\mathbb R^N$. Each $f_i$ is a real polynomial of degree at most $n$, and $\mathbf f=(f_1,\dots,f_N)^\top$. An *equilibrium* is a point where the vector field vanishes. Its *eigenvalues* are those of the Jacobian matrix of the vector field there. The equilibrium is *hyperbolic* if none of these eigenvalues has zero real part; hyperbolic equilibria are the robust ones. Two equilibria are *qualitatively equivalent* if a homeomorphism between neighbourhoods of them maps trajectories onto trajectories, preserving the direction of time. We write $\mathbf x(\mu)=\mathbf y+\mathcal O(\mu)$ if $\|\mathbf x(\mu)-\mathbf y\|\le c\mu$ for all sufficiently small $\mu>0$, with a constant $c>0$ independent of $\mu$.

**Chemical systems.** A monomial $\alpha x_1^{\nu_1}\cdots x_N^{\nu_N}$ (with $\alpha\in\mathbb R$ and $\nu_k\in\mathbb Z_{\ge0}$) in the $i$th component $g_i$ of a polynomial vector field is *chemical* if it is $\ge0$ whenever $x_i=0$ and $x_k\ge0$ for $k\ne i$. That is, a negative monomial in $g_i$ must contain $x_i$. A polynomial dynamical system whose components are all chemical is a *chemical dynamical system* (CDS).

**Quasi-chemical map.** Given $\dot y_i=f_i(\mathbf y)$ of degree $n$, a vector $\mathbf T=(T_1,\dots,T_N)^\top\in\mathbb R^N_{>0}$ and a parameter $\mu>0$, set

$$\frac{dx_i}{dt}=q_i\Big(\mathbf x-\frac{\mathbf T}{\mu}\Big)+\frac{\mu}{T_i}\,x_i\Big[f_i\Big(\mathbf x-\frac{\mathbf T}{\mu}\Big)-q_i\Big(\mathbf x-\frac{\mathbf T}{\mu}\Big)\Big],$$

with $\mathbf x=(x_1,\dots,x_N)^\top$, where the $q_i$ are polynomials of degree at most $n$ that are chemical for all small $\mu$. The right-hand side is a chemical vector field of degree $n+1$, and this CDS is called the *quasi-chemical system*.

**Eigenvalue notation.** For a hyperbolic equilibrium $\mathbf y^*$ of $\dot{\mathbf y}=\mathbf f(\mathbf y)$, let $\lambda_{1,0},\dots,\lambda_{N,0}$ be the eigenvalues of the Jacobian matrix of $\mathbf f$ at $\mathbf y^*$, listed with multiplicity, so that $\lambda_{i,0}$ is the $i$th of them for $i=1,\dots,N$. For an equilibrium $\mathbf x^*(\mu)$ of the quasi-chemical system, let $\lambda_{1,\mu},\dots,\lambda_{N,\mu}$ be the eigenvalues, listed with multiplicity, of the Jacobian matrix of the quasi-chemical vector field at $\mathbf x^*(\mu)$, so that $\lambda_{i,\mu}$ is the $i$th of them.

**Theorem.** The equilibrium part of the statement that robust equilibria and limit cycles are preserved with their stability holds as follows. Let $\mathbf y^*$ be a hyperbolic equilibrium of $\dot{\mathbf y}=\mathbf f(\mathbf y)$. Then, for all sufficiently small $\mu>0$, the quasi-chemical system has a unique hyperbolic equilibrium $\mathbf x^*(\mu)$ in a neighbourhood of $\mathbf y^*+\mathbf T/\mu$, and $\mathbf x^*(\mu)=(\mathbf y^*+\mathbf T/\mu)+\mathcal O(\mu)$. The equilibrium $\mathbf x^*(\mu)$ is qualitatively equivalent to $\mathbf y^*$. In particular, the eigenvalues $\lambda_{1,\mu},\dots,\lambda_{N,\mu}$ at $\mathbf x^*(\mu)$ can be ordered so that $\lim_{\mu\to0}\lambda_{i,\mu}=\lambda_{i,0}$ for all $i=1,\dots,N$, where $\lambda_{1,0},\dots,\lambda_{N,0}$ are the eigenvalues at $\mathbf y^*$.

## Expansion

Substitute $\mathbf x=\mathbf z+\mathbf T/\mu$. Then $x_i\mu/T_i=1+\mu z_i/T_i$, and the system becomes $\dot z_i=f_i(\mathbf z)+\mu\frac{z_i}{T_i}\big(f_i(\mathbf z)-q_i(\mathbf z)\big)$. This is a perturbation of the target that vanishes at $\mu=0$.

## Sources

- T. Plesa, "Mapping dynamical systems into chemical reactions", *Nonlinear Dynamics* 113(22) (2025), 31149–31173, Theorem 4.3(ii) (Section 4), <https://doi.org/10.1007/s11071-025-11622-1> (preprint arXiv:2406.03473).
