# Quasi-chemical map preserves robust bifurcations

This page considers a parameter-dependent polynomial system that is not robust at one parameter value because it undergoes a bifurcation there. It asks whether the chemical dynamical system produced by the quasi-chemical map shows the same bifurcation.

**Setting.** Consider $\dot y_i=f_i(\mathbf y;\boldsymbol\beta)$, $i=1,\dots,N$, with state $\mathbf y=(y_1,\dots,y_N)^\top\in\mathbb R^N$ and parameters $\boldsymbol\beta\in\mathbb R^P$. Each $f_i$ is a polynomial in $\mathbf y$ of degree at most $n$ that depends continuously differentiably on $\boldsymbol\beta$, and $\mathbf f=(f_1,\dots,f_N)^\top$. For $\mathbf T=(T_1,\dots,T_N)^\top$ and $\mu>0$, $\mathbb K+\mathbf T/\mu=\{\mathbf y+\mathbf T/\mu:\mathbf y\in\mathbb K\}$ is the translate of a compact set $\mathbb K\subset\mathbb R^N$.

**Chemical systems.** A monomial $\alpha x_1^{\nu_1}\cdots x_N^{\nu_N}$ (with $\alpha\in\mathbb R$ and $\nu_k\in\mathbb Z_{\ge0}$) in the $i$th component $g_i$ of a polynomial vector field is *chemical* if it is $\ge0$ whenever $x_i=0$ and $x_k\ge0$ for $k\ne i$. That is, a negative monomial in $g_i$ must contain $x_i$. A polynomial dynamical system whose components are all chemical is a *chemical dynamical system* (CDS).

**Robustness and bifurcations.** Two systems are *qualitatively equivalent* on regions $\mathbb U,\mathbb V$ if a homeomorphism $\mathbb U\to\mathbb V$ maps trajectories onto trajectories preserving time direction. Consider perturbations $\dot{\mathbf z}=\mathbf f(\mathbf z;\boldsymbol\beta)+\mathbf F(\mathbf z;\boldsymbol\beta,\mu)$ with $\mathbf F\in C^1$ and $\mathbf F(\cdot;\cdot,0)=0$. The system *undergoes a bifurcation* $\mathcal B$ in $\mathbb K$ at $\boldsymbol\beta^*$ if, at $\boldsymbol\beta=\boldsymbol\beta^*$, it is not robust in $\mathbb K$, that is, some such perturbation is not qualitatively equivalent to it in $\mathbb K$.

The bifurcation is *robust* under the following condition. For every $\varepsilon>0$ and every such $\mathbf F$, there must be $\mu_0>0$ such that, for every $\mu\in(0,\mu_0)$, some $\boldsymbol\beta^{**}$ with $\|\boldsymbol\beta^{**}-\boldsymbol\beta^*\|<\varepsilon$ makes the perturbed system at $\boldsymbol\beta^{**}$ qualitatively equivalent in $\mathbb K$ to the unperturbed system at $\boldsymbol\beta^*$.

**Quasi-chemical map.** Given a vector $\mathbf T\in\mathbb R^N_{>0}$ and a parameter $\mu>0$, set

$$\frac{dx_i}{dt}=q_i\Big(\mathbf x-\frac{\mathbf T}{\mu};\boldsymbol\beta\Big)+\frac{\mu}{T_i}\,x_i\Big[f_i\Big(\mathbf x-\frac{\mathbf T}{\mu};\boldsymbol\beta\Big)-q_i\Big(\mathbf x-\frac{\mathbf T}{\mu};\boldsymbol\beta\Big)\Big],$$

with $\mathbf x=(x_1,\dots,x_N)^\top$, where the $q_i$ are polynomials of degree at most $n$ that are chemical for all small $\mu$. The right-hand side is a chemical vector field of degree $n+1$. This CDS is the *quasi-chemical system*.

**Theorem.** A robust bifurcation at parameter $\boldsymbol\beta^*$ is reproduced by the CDS at a nearby parameter $\boldsymbol\beta^{**}$. That is, if $\dot{\mathbf y}=\mathbf f(\mathbf y;\boldsymbol\beta)$ undergoes a robust bifurcation $\mathcal B$ in a compact $\mathbb K\subset\mathbb R^N$ at $\boldsymbol\beta=\boldsymbol\beta^*$, then for every sufficiently small $\mu>0$ there exists $\boldsymbol\beta^{**}\in\mathbb R^P$, arbitrarily close to $\boldsymbol\beta^*$, such that the quasi-chemical system at $\boldsymbol\beta=\boldsymbol\beta^{**}$ undergoes $\mathcal B$ in $\mathbb K+\mathbf T/\mu\subset\mathbb R^N_{\ge0}$.

## Expansion

Substitute $\mathbf x=\mathbf z+\mathbf T/\mu$. Then $x_i\mu/T_i=1+\mu z_i/T_i$, and the system becomes $\dot z_i=f_i(\mathbf z)+\mu\frac{z_i}{T_i}\big(f_i(\mathbf z)-q_i(\mathbf z)\big)$. This is a perturbation of the target that vanishes at $\mu=0$.

## Sources

- T. Plesa, "Mapping dynamical systems into chemical reactions", *Nonlinear Dynamics* 113(22) (2025), 31149–31173, Theorem 4.4 (Section 4), <https://doi.org/10.1007/s11071-025-11622-1> (preprint arXiv:2406.03473).
