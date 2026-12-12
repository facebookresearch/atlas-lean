# Wigner Threshold Law

Near the threshold of a two-body channel with orbital angular momentum $l$ and short-range interactions, S-matrix elements leading into that channel vanish like $k^{l+1/2}$, so endothermic cross sections rise as $(E-E_{th})^{l+1/2}$ and exothermic ones scale as $k^{2l-1}$.

Consider a multichannel radial scattering problem with finitely many coupled channels. Let channel $a$ have threshold $E_a$, reduced mass $\mu_a$, orbital angular momentum $l\ge0$ and wavenumber $k_a=\sqrt{2\mu_a(E-E_a)}/\hbar$ for $E>E_a$. Assume that every potential matrix element coupling to channel $a$ (including its diagonal element) vanishes for $r>r_0$, or decays like $e^{-\mu r}$ for some $\mu>0$, that channel $a$ carries no Coulomb tail, and that the other channels are open on a neighborhood of $E_a$ with energy-normalized unitary on-shell S-matrix $S(E)$ depending smoothly on $E$ there. Assume the threshold is non-exceptional: there is no bound state or zero-energy resonance of the coupled problem exactly at $E=E_a$. Then, as $E\to E_a^{+}$,

$$
S_{ab}(E)=k_a^{\,l+1/2}\left(c_{ab}+o(1)\right)\quad(b\neq a), \qquad 1-S_{aa}(E)\,e^{-2i\eta_a}=O\!\left(k_a^{2l+1}\right),
$$

for constants $c_{ab}\in\mathbb{C}$, generically nonzero, and a real constant phase $\eta_a$ that is zero when channel $a$ is the only channel at its threshold and the interaction is diagonal there. Consequently, for an incident channel $b\neq a$ with wavenumber $k_b>0$ and partial-wave cross sections $\sigma(b\to a)=\frac{\pi}{k_b^2}(2l+1)|S_{ab}|^2$ and $\sigma(a\to b)=\frac{\pi}{k_a^2}(2l+1)|S_{ba}|^2$,

$$
\sigma(b\to a)=O\!\left((E-E_a)^{l+1/2}\right), \qquad \sigma(a\to b)=O\!\left(k_a^{2l-1}\right),
$$

with the exact power attained whenever $c_{ab}\neq0$. For $l=0$ the second relation is the $1/v$ law. The same exponent $l+1/2$ governs the photodetachment cross section of a negative ion into a neutral atom plus an electron of orbital angular momentum $l$.

## Context

Threshold laws fix the energy dependence of reactive and inelastic cross sections and photodetachment spectra just above an opening channel and are central to cold and ultracold molecular collisions, where $1/v$ behavior of exothermic rates sets loss rates.

## Depends on

None.

## Proof depends on

None.

## Expansion

In the external region the channel-$a$ radial function is a combination of Riccati-Bessel functions $\hat{j}_l(k_ar)\sim(k_ar)^{l+1}$ and $\hat{n}_l(k_ar)\sim(k_ar)^{-l}$; matching to the energy-analytic internal solution through a real symmetric reactance matrix shows that, after rescaling channel $a$ by $k_a^{l+1/2}$, the reactance matrix is smooth at threshold. Converting to the S-matrix with the Cayley transform then produces the stated powers, and unitarity bounds the remainders. The non-exceptional hypothesis excludes a pole of the rescaled reactance matrix at threshold. Prerequisites are small-argument expansions of Riccati-Bessel functions, analytic dependence of internal solutions on energy, and the reactance-to-S-matrix transform with uniform control near threshold.

## Sources

- E. P. Wigner, On the Behavior of Cross Sections Near Thresholds, Phys. Rev. 73, 1002-1009 (1948): [doi:10.1103/PhysRev.73.1002](https://doi.org/10.1103/PhysRev.73.1002)
