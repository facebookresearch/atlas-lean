# Pure Point Diffraction of Regular Model Sets

Every regular cut-and-project set has pure point diffraction, with Bragg peaks on the projected dual lattice and intensities given by the squared Fourier transform of the window, explaining the sharp diffraction spots of quasicrystals.

Let $H$ be a locally compact, $\sigma$-compact, second countable abelian group with Haar measure $\mu_H$, let $d\geq1$, and let $\mathcal{L}\subset\mathbb{R}^d\times H$ be a lattice (a discrete cocompact subgroup) such that the projection $\pi$ to $\mathbb{R}^d$ is injective on $\mathcal{L}$ and the projection $\pi_H$ to $H$ has dense image $\pi_H(\mathcal{L})$. Let $W\subset H$ be compact with $W$ equal to the closure of its interior, nonempty interior, and $\mu_H(\partial W)=0$. The regular model set is $\Lambda=\{\pi(x):x\in\mathcal{L},\ \pi_H(x)\in W\}$. Let $\theta(\mathcal{L})>0$ be the measure of a fundamental domain of $\mathcal{L}$ for Lebesgue measure times $\mu_H$. The dual lattice is $\mathcal{L}^0=\{(k,\chi)\in\mathbb{R}^d\times\widehat{H}: e^{2\pi i k\cdot x}\chi(h)=1\text{ for all }(x,h)\in\mathcal{L}\}$; $\pi$ is injective on $\mathcal{L}^0$, so each $k\in L^{\circledast}=\pi(\mathcal{L}^0)$ has a unique partner $\chi_k\in\widehat{H}$.

**Theorem.** The autocorrelation $\gamma=\lim_{r\to\infty}\operatorname{vol}(B_r)^{-1}\sum_{x,y\in\Lambda\cap B_r}\delta_{x-y}$ exists in the vague topology, where $B_r$ is the ball of radius $r$, and its Fourier transform is the pure point measure

$$
\widehat{\gamma}=\sum_{k\in L^{\circledast}}|a(k)|^2\,\delta_k,\qquad a(k)=\frac{1}{\theta(\mathcal{L})}\int_W\chi_k(h)\,d\mu_H(h).
$$

## Context

Shechtman's discovery of sharp diffraction with icosahedral symmetry showed that long-range order without periodicity exists in matter; model sets are the mathematical description of ideal quasicrystals, and this theorem is the rigorous reason their diffraction consists solely of Bragg peaks.

## Depends on

None.

## Proof depends on

None.

## Expansion

Uniform distribution of the internal coordinates $\pi_H(x)$, $x\in\mathcal{L}$, in $W$ (Weyl equidistribution for the dense lattice projection, which uses $\mu_H(\partial W)=0$) shows that $\Lambda$ has density $\mu_H(W)/\theta(\mathcal{L})$ and that the autocorrelation coefficients are $\eta(z)=\mu_H(W\cap(W-z^\star))/\theta(\mathcal{L})$ for $z$ in the difference set, where $z^\star$ is the internal partner of $z$. Thus $\gamma$ is a weighted Dirac comb on a model set with weight function obtained from the continuous function $1_W*1_{-W}$ on $H$. The Poisson summation formula for the lattice $\mathcal{L}$ applied to this weighted comb, with an approximation of $1_W*1_{-W}$ by functions with compactly supported Fourier transform, yields the pure point formula. Prerequisites are Fourier analysis on locally compact abelian groups, the Poisson summation formula for lattices in $\mathbb{R}^d\times H$, Weyl equidistribution for cut-and-project schemes, and vague convergence of translation-bounded measures.

## Sources

- [M. Baake, U. Grimm, Aperiodic Order Vol. 1: A Mathematical Invitation, Cambridge University Press (2013), Thm. 9.4](https://doi.org/10.1017/CBO9781139025256)
- [A. Hof, On diffraction by aperiodic structures, Communications in Mathematical Physics 169 (1995) 25-43](https://doi.org/10.1007/BF02101595)
