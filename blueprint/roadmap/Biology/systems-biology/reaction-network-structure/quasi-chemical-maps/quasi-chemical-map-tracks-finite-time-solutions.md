# Quasi-chemical map tracks finite-time solutions

This page compares one solution of a polynomial dynamical system over a finite time interval with the solution of the chemical dynamical system that the quasi-chemical map produces, started at the translated initial point.

**Setting.** Consider the polynomial dynamical system $\dot y_i=f_i(\mathbf y)$, $i=1,\dots,N$, with state $\mathbf y=(y_1,\dots,y_N)^\top\in\mathbb R^N$ and time $t\ge0$. Each $f_i$ is a real polynomial of degree at most $n$, and $\mathbf f=(f_1,\dots,f_N)^\top$. We write $\mathbf x(\mu)=\mathbf y+\mathcal O(\mu)$ if $\|\mathbf x(\mu)-\mathbf y\|\le c\mu$ for all sufficiently small $\mu>0$, with a constant $c>0$ independent of $\mu$. For quantities that depend on $t$, the estimate holds *uniformly* on an interval when one constant $c$ serves for every $t$ in it.

**Chemical systems.** A monomial $\alpha x_1^{\nu_1}\cdots x_N^{\nu_N}$ (with $\alpha\in\mathbb R$ and $\nu_k\in\mathbb Z_{\ge0}$) in the $i$th component $g_i$ of a polynomial vector field is *chemical* if it is $\ge0$ whenever $x_i=0$ and $x_k\ge0$ for $k\ne i$. That is, a negative monomial in $g_i$ must contain $x_i$. A polynomial dynamical system whose components are all chemical is a *chemical dynamical system* (CDS).

**Quasi-chemical map.** Given $\dot y_i=f_i(\mathbf y)$ of degree $n$, a vector $\mathbf T=(T_1,\dots,T_N)^\top\in\mathbb R^N_{>0}$ and a parameter $\mu>0$, set

$$\frac{dx_i}{dt}=q_i\Big(\mathbf x-\frac{\mathbf T}{\mu}\Big)+\frac{\mu}{T_i}\,x_i\Big[f_i\Big(\mathbf x-\frac{\mathbf T}{\mu}\Big)-q_i\Big(\mathbf x-\frac{\mathbf T}{\mu}\Big)\Big],$$

with $\mathbf x=(x_1,\dots,x_N)^\top$, where the $q_i$ are polynomials of degree at most $n$ that are chemical for all small $\mu$. The right-hand side is a chemical vector field of degree $n+1$, and this CDS is called the *quasi-chemical system*.

**Theorem.** Robust trajectories on finite time intervals are approximated uniformly. Precisely, let $\mathbf y(t)$ be the solution of $\dot{\mathbf y}=\mathbf f(\mathbf y)$ with $\mathbf y(0)=\mathbf y_0$, defined for all $t\in[0,t_0]$ for some finite $t_0>0$. Then, for all sufficiently small $\mu>0$, the quasi-chemical system has a unique solution $\mathbf x(t;\mu)$ for all $t\in[0,t_0]$ with $\mathbf x(0;\mu)=\mathbf y_0+\mathbf T/\mu$, and $\mathbf x(t;\mu)=(\mathbf y(t)+\mathbf T/\mu)+\mathcal O(\mu)$ uniformly for $t\in[0,t_0]$.

## Expansion

Substitute $\mathbf x=\mathbf z+\mathbf T/\mu$. Then $x_i\mu/T_i=1+\mu z_i/T_i$, and the system becomes $\dot z_i=f_i(\mathbf z)+\mu\frac{z_i}{T_i}\big(f_i(\mathbf z)-q_i(\mathbf z)\big)$. This is a perturbation of the target that vanishes at $\mu=0$.

## Sources

- T. Plesa, "Mapping dynamical systems into chemical reactions", *Nonlinear Dynamics* 113(22) (2025), 31149–31173, Theorem 4.3(i) (Section 4), <https://doi.org/10.1007/s11071-025-11622-1> (preprint arXiv:2406.03473).
