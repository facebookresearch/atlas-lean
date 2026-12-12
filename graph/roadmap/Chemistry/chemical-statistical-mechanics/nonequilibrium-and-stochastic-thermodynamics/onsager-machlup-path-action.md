# Onsager-Machlup Path Action

For a diffusion with smooth bounded drift and constant noise intensity, the probability of staying in a thin uniform tube around a smooth path, relative to that for Brownian motion around zero, tends to the exponential of minus the Onsager-Machlup action.

Let $d\ge1$, $\varepsilon>0$, $T_{f}>0$, and let $b:\mathbb{R}^{d}\to\mathbb{R}^{d}$ be $C^{2}$ with $b$ and its first and second derivatives bounded. Let $X$ solve $dX_{t}=b(X_{t})\,dt+\sqrt{2\varepsilon}\,dW_{t}$ with $X_{0}=x_{0}$, where $W$ is a standard $d$-dimensional Brownian motion. Let $\varphi\in C^{2}([0,T_{f}];\mathbb{R}^{d})$ with $\varphi(0)=x_{0}$. Then

$$
\lim_{r\downarrow0}\frac{\mathbb{P}\big(\sup_{0\le t\le T_{f}}|X_{t}-\varphi(t)|<r\big)}{\mathbb{P}\big(\sup_{0\le t\le T_{f}}|\sqrt{2\varepsilon}\,W_{t}|<r\big)}=\exp\big(-\mathrm{OM}(\varphi)\big),
$$

where $|\cdot|$ is the Euclidean norm and the Onsager-Machlup functional is

$$
\mathrm{OM}(\varphi)=\frac{1}{4\varepsilon}\int_{0}^{T_{f}}\big|\dot\varphi(t)-b(\varphi(t))\big|^{2}dt+\frac12\int_{0}^{T_{f}}(\nabla\cdot b)(\varphi(t))\,dt .
$$

Thus the minimizers of $\mathrm{OM}$ among such paths with fixed endpoints are the most probable tubular paths.

## Context

The Onsager-Machlup action is the Lagrangian of the most probable path of a diffusion and underlies path-sampling and minimum-action methods for rare events such as chemical reactions and conformational transitions.

## Depends on

None.

## Proof depends on

None.

## Expansion

By Girsanov's theorem, the law of $X-\varphi$ is absolutely continuous with respect to that of $\sqrt{2\varepsilon}W$, with a density whose exponent contains a deterministic part, a stochastic integral $\int(b(\varphi+\sqrt{2\varepsilon}W)-\dot\varphi)\cdot dW$ and a quadratic term. Taylor expanding $b$ around $\varphi$, the stochastic integrals conditioned on the small-ball event $\{\sup|\sqrt{2\varepsilon}W|<r\}$ have conditional exponential moments tending to $1$, except for the term $\int\langle Db(\varphi)W,dW\rangle$ whose symmetric part produces, via Ito's formula, the divergence correction. Key sub-lemmas: Girsanov's theorem, small-ball estimates for Brownian motion in the uniform norm, the lemma that conditional exponential moments of the relevant stochastic integrals converge to $1$ (the key lemma in the Ikeda-Watanabe proof), and the decomposition of a matrix into symmetric and antisymmetric parts with control of Levy area terms.

## Sources

- [L. Onsager and S. Machlup, Fluctuations and irreversible processes, Phys. Rev. 91 (1953) 1505-1512](https://doi.org/10.1103/PhysRev.91.1505)
- [D. Durr and A. Bach, The Onsager-Machlup function as Lagrangian for the most probable path of a diffusion process, Commun. Math. Phys. 60 (1978) 153-170](https://doi.org/10.1007/BF01609446)
