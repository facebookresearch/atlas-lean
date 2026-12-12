# Luttinger Theorem on Fermi-Surface Volume Invariance

To all orders of perturbation theory, the momentum-space volume enclosed by the interacting Fermi surface of a normal Fermi system equals that of free fermions at the same density, independently of the interaction.

Consider spin-$\tfrac12$ fermions in $\mathbb{R}^d$ (or in a crystal with Brillouin zone $\mathrm{BZ}$) with single-particle dispersion $\varepsilon_{\mathbf{k}}$, chemical potential $\mu$, a translation-invariant spin-independent two-body interaction, and total density $n$, with $n_{\sigma} = n/2$ particles per spin per unit volume. Let $G(\mathbf{k}, \omega) = (\omega - \varepsilon_{\mathbf{k}} + \mu - \Sigma(\mathbf{k},\omega))^{-1}$ be the zero-temperature time-ordered single-particle Green's function with self-energy $\Sigma$, with frequency $\omega$ measured from $\mu$. Assume the normal Fermi-liquid hypotheses:

1. $\Sigma$ is given by the sum of skeleton diagrams, equivalently $\Sigma = \delta\Phi/\delta G$ for the Luttinger–Ward functional $\Phi[G]$, and $\Phi$ is invariant under a uniform shift of the frequency argument of $G$;
2. $\Sigma(\mathbf{k}, 0)$ is real for every $\mathbf{k}$, and $\operatorname{Im}\Sigma(\mathbf{k},\omega) = O(\omega^2)$ as $\omega \to 0$;
3. for each $\mathbf{k}$, $G(\mathbf{k},\omega) = \omega^{-1} + O(\omega^{-2})$ as $\lvert\omega\rvert \to \infty$; the anomalous-term integral below converges absolutely, and the density integral is defined with the convergence factor $e^{i\omega 0^{+}}$ by closing the frequency contour in the upper half-plane.

Define the interacting Fermi sea $S = \{\mathbf{k} : \mu - \varepsilon_{\mathbf{k}} - \Sigma(\mathbf{k}, 0) > 0\}$, the region where $G(\mathbf{k},0) > 0$. Then

$$
\frac{\operatorname{vol}(S)}{(2\pi)^d} = n_{\sigma} = \frac{n}{2}.
$$

The key identity is the vanishing of the anomalous term

$$
\int_{-\infty}^{\infty} \frac{d\omega}{2\pi i} \int \frac{d^dk}{(2\pi)^d}\, G(\mathbf{k},\omega)\, \frac{\partial \Sigma(\mathbf{k},\omega)}{\partial \omega}\, e^{i\omega 0^{+}} = 0,
$$

which reduces the density per spin, $n_{\sigma} = \int \frac{d\omega}{2\pi i}\int \frac{d^dk}{(2\pi)^d}\, G\, e^{i\omega 0^+}$, to the volume of $S$.

## Context

Luttinger's theorem is the basic counting constraint on metals: interactions can deform the Fermi surface but cannot change the volume it encloses. It is used to diagnose non-Fermi-liquid and fractionalized phases, and to check approximate many-body treatments of correlated electronic solids.

## Depends on

None.

## Proof depends on

None.

## Expansion

Write $n_\sigma$ as the equal-time limit of $G$ and use $G = \partial_\omega \ln G^{-1} + G\,\partial_\omega \Sigma$, which holds since $\partial_\omega G^{-1} = 1 - \partial_\omega\Sigma$. The logarithmic-derivative term integrates, after closing the frequency contour, to a jump in $\arg G(\mathbf{k}, \omega)$ across $\omega = 0$, giving the indicator of $S$ by the reality of $\Sigma(\mathbf{k},0)$. The anomalous term equals the change of $\Phi[G]$ under an infinitesimal frequency translation, by the stationarity relation $\Sigma = \delta\Phi/\delta G$, and so vanishes by the shift invariance of $\Phi$. The argument is diagrammatic: a rigorous version requires a nonperturbative construction of $\Phi$ with the stated invariance, control of the $e^{i\omega 0^+}$ convergence factor, and justification of the contour deformation for the self-energy's analytic structure. A proof must establish these, beyond the elementary residue and argument-principle lemmas.

## Sources

- [J. M. Luttinger, Fermi surface and some simple equilibrium properties of a system of interacting fermions, Phys. Rev. 119 (1960) 1153–1163](https://doi.org/10.1103/PhysRev.119.1153)
- [J. M. Luttinger, J. C. Ward, Ground-state energy of a many-fermion system. II, Phys. Rev. 118 (1960) 1417–1427](https://doi.org/10.1103/PhysRev.118.1417)
