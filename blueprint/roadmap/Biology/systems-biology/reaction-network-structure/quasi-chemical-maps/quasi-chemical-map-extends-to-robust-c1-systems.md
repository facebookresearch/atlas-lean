# Quasi-chemical map extends to robust C1 systems

The quasi-chemical map turns polynomial dynamical systems into chemical ones. This page asks whether a robust dynamical system with a continuously differentiable but non-polynomial vector field can first be replaced by a polynomial system with the same qualitative behaviour, so that the map can then be applied.

**Setting.** Consider $\dot{\mathbf y}=\mathbf h(\mathbf y)$, with state $\mathbf y\in\mathbb R^N$ and a vector field $\mathbf h:\mathbb R^N\to\mathbb R^N$ that is continuously differentiable ($C^1$) but not necessarily polynomial. Let $\mathbb K\subset\mathbb R^N$ be compact. For $\varepsilon>0$, the Weierstrass approximation theorem supplies a polynomial vector field $\mathbf f_\varepsilon$ and a $C^1$ vector field $\mathbf F_\varepsilon:\mathbb R^N\to\mathbb R^N$ such that $\mathbf h(\mathbf y)=\mathbf f_\varepsilon(\mathbf y)+\mathbf F_\varepsilon(\mathbf y)$ for all $\mathbf y\in\mathbb K$ and $\max_{\mathbf y\in\mathbb K}\big(\|\mathbf F_\varepsilon(\mathbf y)\|+\|\nabla\mathbf F_\varepsilon(\mathbf y)\|\big)<\varepsilon$. Here $\nabla\mathbf F_\varepsilon$ is the Jacobian matrix of $\mathbf F_\varepsilon$.

**Robustness.** Two systems are *qualitatively equivalent* on regions $\mathbb U,\mathbb V$ if a homeomorphism $\mathbb U\to\mathbb V$ maps trajectories onto trajectories preserving time direction. A system $\dot{\mathbf y}=\mathbf h(\mathbf y)$ is *robust* (structurally stable) on a compact set $\mathbb K$ if every $C^1$ perturbation $\dot{\mathbf z}=\mathbf h(\mathbf z)+\mathbf F(\mathbf z;\mu)$ with $\mathbf F(\cdot;0)=0$ is qualitatively equivalent to it on $\mathbb K$ for all small $\mu>0$.

**Chemical systems.** A monomial $\alpha x_1^{\nu_1}\cdots x_N^{\nu_N}$ (with $\alpha\in\mathbb R$ and $\nu_k\in\mathbb Z_{\ge0}$) in the $i$th component $g_i$ of a polynomial vector field is *chemical* if it is $\ge0$ whenever $x_i=0$ and $x_k\ge0$ for $k\ne i$. A polynomial dynamical system whose components are all chemical is a *chemical dynamical system* (CDS).

**Quasi-chemical map.** Given a polynomial system $\dot y_i=f_i(\mathbf y)$ of degree $n$, a vector $\mathbf T=(T_1,\dots,T_N)^\top\in\mathbb R^N_{>0}$ and a parameter $\mu>0$, set $\frac{dx_i}{dt}=q_i(\mathbf x-\mathbf T/\mu)+\frac{\mu}{T_i}x_i\big[f_i(\mathbf x-\mathbf T/\mu)-q_i(\mathbf x-\mathbf T/\mu)\big]$. In this formula, $\mathbf x=(x_1,\dots,x_N)^\top$, and the $q_i$ are polynomials of degree at most $n$ that are chemical for all small $\mu$. The resulting vector field is chemical.

**Theorem.** Polynomial approximation extends the construction to robust non-polynomial $C^1$ systems, which are first approximated by polynomial ones. Precisely, if $\dot{\mathbf y}=\mathbf h(\mathbf y)$ is robust in $\mathbb K$, then for every sufficiently small $\varepsilon>0$ the polynomial system $\dot{\mathbf y}=\mathbf f_\varepsilon(\mathbf y)$ is qualitatively equivalent to $\dot{\mathbf y}=\mathbf h(\mathbf y)$ in $\mathbb K$, so that the quasi-chemical map can then be applied to $\mathbf f_\varepsilon$.

## Sources

- T. Plesa, "Mapping dynamical systems into chemical reactions", *Nonlinear Dynamics* 113(22) (2025), 31149–31173, Theorem G.1 (Appendix G), <https://doi.org/10.1007/s11071-025-11622-1> (preprint arXiv:2406.03473).
