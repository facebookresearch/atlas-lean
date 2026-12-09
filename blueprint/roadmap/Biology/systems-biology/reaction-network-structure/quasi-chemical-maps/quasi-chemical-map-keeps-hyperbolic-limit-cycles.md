# Quasi-chemical map keeps hyperbolic limit cycles

This page asks what becomes of a hyperbolic limit cycle of a polynomial dynamical system under the quasi-chemical map: whether the resulting chemical dynamical system has a matching cycle, how closely it follows the original, and how its period and characteristic exponents compare.

**Setting.** Consider the polynomial dynamical system $\dot y_i=f_i(\mathbf y)$, $i=1,\dots,N$, with state $\mathbf y=(y_1,\dots,y_N)^\top\in\mathbb R^N$ and time $t$. Each $f_i$ is a real polynomial of degree at most $n$, and $\mathbf f=(f_1,\dots,f_N)^\top$. A *limit cycle* $\mathbf y_{\tau_0}$ of *period* $\tau_0>0$ is an isolated non-constant solution with $\mathbf y_{\tau_0}(t+\tau_0)=\mathbf y_{\tau_0}(t)$, where $\tau_0$ is the smallest such number. Along it, the linearized equation $\dot{\mathbf v}=D\mathbf f(\mathbf y_{\tau_0}(t))\mathbf v$ has a monodromy matrix (its solution map over one period) with eigenvalues $e^{\rho_{i,0}\tau_0}$. The numbers $\rho_{1,0},\dots,\rho_{N,0}$ are the cycle's *characteristic exponents*, and one of them is zero, for the direction along the cycle. The cycle is *hyperbolic* if the other $N-1$ exponents have nonzero real part; hyperbolic limit cycles are the robust ones. Two limit cycles are *qualitatively equivalent* if a homeomorphism between neighbourhoods of them maps trajectories onto trajectories, preserving the direction of time. We write $\mathbf x(\mu)=\mathbf y+\mathcal O(\mu)$ if $\|\mathbf x(\mu)-\mathbf y\|\le c\mu$ for all sufficiently small $\mu>0$, with a constant $c>0$ independent of $\mu$. For quantities that depend on $t$, the estimate holds *uniformly* on an interval when one constant $c$ serves for every $t$ in it.

**Chemical systems.** A monomial $\alpha x_1^{\nu_1}\cdots x_N^{\nu_N}$ (with $\alpha\in\mathbb R$ and $\nu_k\in\mathbb Z_{\ge0}$) in the $i$th component $g_i$ of a polynomial vector field is *chemical* if it is $\ge0$ whenever $x_i=0$ and $x_k\ge0$ for $k\ne i$. That is, a negative monomial in $g_i$ must contain $x_i$. A polynomial dynamical system whose components are all chemical is a *chemical dynamical system* (CDS).

**Quasi-chemical map.** Given $\dot y_i=f_i(\mathbf y)$ of degree $n$, a vector $\mathbf T=(T_1,\dots,T_N)^\top\in\mathbb R^N_{>0}$ and a parameter $\mu>0$, set

$$\frac{dx_i}{dt}=q_i\Big(\mathbf x-\frac{\mathbf T}{\mu}\Big)+\frac{\mu}{T_i}\,x_i\Big[f_i\Big(\mathbf x-\frac{\mathbf T}{\mu}\Big)-q_i\Big(\mathbf x-\frac{\mathbf T}{\mu}\Big)\Big],$$

with $\mathbf x=(x_1,\dots,x_N)^\top$, where the $q_i$ are polynomials of degree at most $n$ that are chemical for all small $\mu$. The right-hand side is a chemical vector field of degree $n+1$, and this CDS is called the *quasi-chemical system*. The translate $\mathbf y_{\tau_0}+\mathbf T/\mu$ is the cycle shifted by $\mathbf T/\mu$.

**Theorem.** Under the quasi-chemical map, robust limit cycles are preserved with their stability. Precisely, let $\mathbf y_{\tau_0}$ be a hyperbolic limit cycle of $\dot{\mathbf y}=\mathbf f(\mathbf y)$ with period $\tau_0>0$ and characteristic exponents $\rho_{1,0},\dots,\rho_{N,0}$. Then, for all sufficiently small $\mu>0$, the quasi-chemical system has a unique hyperbolic limit cycle $\mathbf x_{\tau_\mu}$ with period $\tau_\mu>0$ in a neighbourhood of $\mathbf y_{\tau_0}+\mathbf T/\mu$. It satisfies $\mathbf x_{\tau_\mu}(t)=(\mathbf y_{\tau_0}(t)+\mathbf T/\mu)+\mathcal O(\mu)$ uniformly over finite time intervals, and $\tau_\mu=\tau_0+\mathcal O(\mu)$. The limit cycle $\mathbf x_{\tau_\mu}$ is qualitatively equivalent to $\mathbf y_{\tau_0}$. In particular, its characteristic exponents $\rho_{1,\mu},\dots,\rho_{N,\mu}$ can be ordered so that $\lim_{\mu\to0}\rho_{i,\mu}=\rho_{i,0}$ for all $i=1,\dots,N$.

## Expansion

Substitute $\mathbf x=\mathbf z+\mathbf T/\mu$. Then $x_i\mu/T_i=1+\mu z_i/T_i$, and the system becomes $\dot z_i=f_i(\mathbf z)+\mu\frac{z_i}{T_i}\big(f_i(\mathbf z)-q_i(\mathbf z)\big)$. This is a perturbation of the target that vanishes at $\mu=0$.

## Sources

- T. Plesa, "Mapping dynamical systems into chemical reactions", *Nonlinear Dynamics* 113(22) (2025), 31149–31173, Theorem 4.3(iii) (Section 4), <https://doi.org/10.1007/s11071-025-11622-1> (preprint arXiv:2406.03473).
