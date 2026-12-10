# Coercivity of the elastic-cortex energy

This page concerns the total energy of the elastic-cortex model of adhesion-independent cell migration in a channel. It asks how this energy is bounded from below in terms of the stretching of the cortex when the cytoplasmic pressure is small enough.

**Setting.** A cell confined between two plates is represented by its actin cortex, a closed curve $X : \mathbb{T} \to \mathbb{R}^2$ parametrized by the amount of actin $s \in \mathbb{T} = [0,1)$, whose total is normalized to $1$. The cortex resists stretching but not compression, the cytoplasm has a constant excess pressure $p>0$, and the channel $\Omega_c \subset \mathbb{R}^2$ is softened by an obstacle potential $W_\delta = (\delta + \rho_\delta * \mathbf{1}_{\Omega_c})^{-1}$. Here $\delta>0$ measures the softness of the walls, $\mathbf{1}_{\Omega_c}$ is the indicator function of $\Omega_c$, $\rho_\delta$ is a positive regularization kernel that approximates the Dirac delta as $\delta\to 0$, and $*$ is convolution. These give the energy

$$E_\delta(X) = \int_{\mathbb{T}}\Big(\tfrac12(|\partial_s X| - 1)_+^2 + \tfrac{p}{2}X\cdot\partial_s X^\perp + W_\delta(X)\Big)\,ds$$

for $X \in H^1(\mathbb{T})^2$, and $E_\delta(X) = +\infty$ otherwise. Here $(a)_+ = \max(a,0)$ and $(a,b)^\perp = (-b,a)$. The pressure term equals $-p|\Omega|$, where $\Omega$ is the region enclosed by the curve. The norm of $L^2(\mathbb{T})^2$ is written $\|\cdot\|_2$.

**Lemma.** If $p < 2\pi$, then $E_\delta(X) \ge \tfrac12\big(1 - \tfrac{p}{2\pi}\big)\|\partial_s X\|_2^2 - \|\partial_s X\|_2 \ge -\pi/(2\pi - p)$.

## Expansion

Coercivity rests on the isoperimetric inequality $|\Omega| \le L^2/(4\pi)$, where $L$ is the length of the curve. In the existence analysis it gives discrete energy bounds that are uniform in the time step and in $\delta$.

## Sources

- G. Jankowiak, D. Peurichard, A. Reversat, C. Schmeiser and M. Sixt, "Modelling adhesion-independent cell migration", arXiv:1903.09426 (2019), Lemma 1 (Coercivity), <https://doi.org/10.48550/arXiv.1903.09426>.
