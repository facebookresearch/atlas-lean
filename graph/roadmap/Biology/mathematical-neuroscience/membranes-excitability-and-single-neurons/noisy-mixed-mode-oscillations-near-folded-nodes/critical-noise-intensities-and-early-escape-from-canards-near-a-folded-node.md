# Critical noise intensities and early escape from canards near a folded node

**Setting.** Fast–slow systems with one fast and two slow variables, $\epsilon\dot x = f(x,y,z)$, $(\dot y,\dot z) = g(x,y,z)$, model neurons and other excitable systems that show *mixed-mode oscillations* (MMOs): alternating large relaxation spikes and small-amplitude oscillations (SAOs). Near a generic *folded node* of the critical manifold the system can be brought to the normal form

$$\epsilon\dot x = y - x^2, \qquad \dot y = -(\mu+1)x - z, \qquad \dot z = \tfrac{\mu}{2},$$

with eigenvalue ratio $\mu \in (0,1)$. Deterministically (Wechselberger, Benoît, Brøns–Krupa–Wechselberger), the strong and weak singular canards perturb to maximal *primary canards*; assuming $\mu^{-1} \notin \mathbb Z$ and $\epsilon$ small, if $2k+1 < \mu^{-1} < 2k+3$ and $\mu^{-1} \ne 2(k+1)$ there are $k$ *secondary canards*, the $j$-th twisting $2j+1$ times around the weak canard within an $O(\sqrt\epsilon)$ neighborhood of the fold, and these canards organize the SAO patterns. In the rescaled variables below, there is a constant $c_0 > 0$ of order one (the source locates it in $[\pi/4, 1]$) such that the distance of the $k$-th secondary canard to the weak canard on $\{z = 0\}$ is $O(e^{-c_0(2k+1)^2\mu})$ as $\mu \to 0$.

The stochastic system adds independent Gaussian white noise of intensity $\sigma$ to the fast variable and $\sigma' = \rho\sigma$ to the slow variable $y$. After the blow-up $x \mapsto \sqrt\epsilon\,x$, $y \mapsto \epsilon y$ and the rescaling $(\sigma, \sigma') \mapsto \epsilon^{3/4}(\sigma, \sigma')$ it reads

$$dx_s = (y_s - x_s^2)\,ds + \sigma\,dW^{(1)}_s, \qquad dy_s = \big[-(\mu+1)x_s - z_s\big]ds + \sigma'\,dW^{(2)}_s, \qquad dz_s = \tfrac{\mu}{2}\,ds,$$

and $z$ is used as time. Fix $z_0 < 0$ and a deterministic solution $(x^{\det}_z, y^{\det}_z)$ (a maximal canard), let

$$A(x) = \begin{pmatrix} -4x & 2 \\ -2(\mu+1) & 0 \end{pmatrix}, \qquad F^0 = \begin{pmatrix} \sqrt2 & 0 \\ 0 & \sqrt2\,\rho \end{pmatrix},$$

and let $V(z)$ solve $\mu V' = A(x^{\det}_z)V + VA(x^{\det}_z)^{\mathsf T} + F^0(F^0)^{\mathsf T}$ with $V(z_0) = 0$, so that $\sigma^2V(z)$ is the covariance of the linearized deviation from the canard.

**Theorem (covariance and concentration in covariance tubes).**

1. There are constants $c_+ > c_- > 0$ and $K > 0$ such that for all small $\mu > 0$, $c_-/|z| \le V_{11}(z), V_{22}(z) \le c_+/|z|$ for $z_0 + K\mu|\log\mu| \le z \le -\sqrt\mu$, and $c_-/\sqrt\mu \le V_{11}(z), V_{22}(z) \le c_+/\sqrt\mu$ for $|z| \le \sqrt\mu$.
2. Let $\bar V$ solve the same equation with a positive definite $\bar V(z_0)$ such that the entries of $\bar V(z_0)$ and $\bar V(z_0)^{-1}$ are bounded uniformly in $\mu$, let $\zeta = (x, y) - (x^{\det}_z, y^{\det}_z)$, $\mathcal B(r) = \{(x,y,z) : z_0 \le z \le \sqrt\mu,\ \langle\zeta, \bar V(z)^{-1}\zeta\rangle < r^2\}$, and $\tau_{\mathcal B(r)}$ the first exit time from it. There are constants $\Delta_0, r_0, \mu_0 > 0$ such that for all $0 < \Delta < \Delta_0$, $\sigma < r < r_0\mu^{3/4}$ and $\mu \le \mu_0$,

    $$\mathbb{P}\{\tau_{\mathcal{B}(r)} < z\} \le C_+(z,z_0)\,e^{-\kappa_0 r^2/(2\sigma^2)},\qquad \kappa_0 = 1 - O(\Delta) - O(r\mu^{-3/4}) - O(\sigma^2/r^2),$$

    for all $z \le \sqrt\mu$, where $C_+(z, z_0) = 1 + \dfrac{C}{\Delta\mu}\Big(\dfrac{r}{\sigma}\Big)^2\displaystyle\int_{z_0}^z x^{\det}_s\,ds$ for a constant $C$.

**Theorem (early escape).** For $z > \sqrt\mu$ take the weak canard $(x^{\det}_z, y^{\det}_z) = (-z, z^2 - \mu/2)$, which follows the repelling slow manifold, and for $\eta > 0$ the tube $\mathcal D(\eta) = \{(x,y,z) : z \ge \sqrt\mu,\ (x - x^{\det}_z)^2 + (y - y^{\det}_z)^2 < \eta^2 z\}$ around it. There are constants $\kappa = \kappa(\eta) > 0$, $C_0 > 0$ and $\gamma_1, \gamma_2 > 0$ such that, whenever $\sigma|\log\sigma|^{\gamma_1} \le \mu^{3/4}$,

$$\mathbb{P}\{\tau_{\mathcal{D}(\eta)} > z\} \le C_0|\log\sigma|^{\gamma_2}\exp\Big(-\kappa\frac{z^2 - \mu}{\mu|\log\sigma|}\Big),$$

so paths typically jump away after $z$ of order $\sqrt{\mu|\log\sigma|}$, much earlier than deterministic canards, which can change the global MMO pattern.

## Remarks

The source's claims beyond the statement above. Berglund, Gentz and Kuehn (arXiv:1011.3193v1, Section 6.3, pp. 23–24) compare the spacing estimate $O(e^{-c_0(2k+1)^2\mu})$ from the $k$-th canard to the weak canard with a tube width of order $\mu^{-1/4}\sigma$ at $z=0$. This suggests the scale $\sigma_k(\mu)=\mu^{1/4}e^{-c_0(2k+1)^2\mu}$ at which noise can obscure the corresponding small oscillations. Corollary 6.3 writes the comparison as $\sigma>\sigma_k(\mu)$, but the estimates do not give an exact overlap cutoff for the covariance ellipsoids.

## Expansion

Before the fold, solutions are attracted towards the slow manifold, so noise-induced deviations saturate at a level set by the linearization, giving Gaussian covariance tubes whose width grows like $\sigma|z|^{-1/2}$ and reaches $\sigma\mu^{-1/4}$ near the folded node. Comparing this width with the spacing from the weak canard motivates the heuristic noise scale in Remarks. After the fold, the repelling dynamics amplify fluctuations exponentially at a rate proportional to $z^2/\mu$, so noise of size $\sigma$ is amplified to order one after a delay of order $\sqrt{\mu|\log\sigma|}$; this early-jump mechanism can remove SAOs or change their number in an MMO pattern.

## Sources

- Nils Berglund, Barbara Gentz and Christian Kuehn, "Hunting French ducks in a noisy environment", Journal of Differential Equations 252 (2012), 4786–4841, <https://doi.org/10.1016/j.jde.2012.01.015>; numbering as in arXiv:1011.3193: Proposition 3.1, Theorems 3.2–3.4, Theorem 4.4, Theorems 6.1–6.2, Corollary 6.3 and Theorem 6.4.
