# Sivashinsky Diffusional-Thermal Cellular Instability Theorem

In the near-equidiffusional thermal-diffusive flame model, the planar flame is cellularly unstable exactly when the reduced Lewis number is below $-2$, and the weakly nonlinear front dynamics near this threshold obey the Kuramoto–Sivashinsky equation.

Work in units of the planar flame thickness and speed, in a frame where fresh gas enters from $x=-\infty$ with unit speed. Let $l = \beta(\mathrm{Le}-1)$ be the reduced Lewis number, with $\beta$ the Zeldovich number. The near-equidiffusional (NEF) model, obtained as $\beta\to\infty$ with $l$ fixed, has a reaction sheet $x = F(\mathbf{y},t)$, $\mathbf{y} \in \mathbb{R}^{d-1}$, a reduced temperature $\Theta$ and an enthalpy perturbation $H$:

$$
\Theta_t + \Theta_x = \Delta\Theta \ (x<F), \qquad \Theta = 1 \ (x>F), \qquad H_t + H_x = \Delta H + l\,\Delta\Theta \ (x \ne F),
$$

with $\Theta \to 0$ as $x\to-\infty$, $H$ bounded, and at the sheet $[\Theta]=[H]=0$, $[\partial_n H] = -l\,[\partial_n\Theta]$ and $[\partial_n \Theta] = -e^{H/2}$, where $n$ is the unit normal pointing to the burnt side and $[\cdot]$ is burnt minus fresh. The planar flame is $F=0$, $\Theta=e^{x}$ and $H=-l\,x\,e^{x}$ for $x<0$, $\Theta=1$ and $H=0$ for $x>0$.

(i) Dispersion relation. The linearized problem about the planar flame has a normal mode proportional to $e^{\omega t + i\mathbf{k}\cdot\mathbf{y}}$, bounded in $x$, if and only if

$$
2\Gamma^2(\Gamma-1) + l\,(\Gamma - 1 - 2\omega) = 0, \qquad \Gamma = \sqrt{1+4\omega+4k^2}, \quad \operatorname{Re}\Gamma>0,
$$

where $k = |\mathbf{k}|$.

(ii) Long waves. The branch with $\omega \to 0$ as $k\to 0$ satisfies

$$
\omega(k) = -\left(1+\tfrac{l}{2}\right)k^2 + \frac{(l-6)\,l^2}{8}\,k^4 + O(k^6),
$$

so near $l=-2$ one has $\omega \approx -(1+l/2)k^2 - 4k^4$, and the planar flame is unstable to long cellular perturbations if and only if $l<-2$.

(iii) Weakly nonlinear limit. Put $\alpha = -(1+l/2)$. As $\alpha \to 0^+$, a formal multiple-scale expansion with $F = \alpha\,\phi(\alpha^{1/2}\mathbf{y}, \alpha^2 t)$ to leading order gives, after this rescaling of variables,

$$
\phi_t + \tfrac12|\nabla\phi|^2 + \Delta\phi + 4\Delta^2\phi = 0,
$$

the Kuramoto–Sivashinsky equation (its sign convention for $\phi$ depends on the orientation of $x$).

(iv) Pulsating branch. For $l>0$ a complex-conjugate pair of roots of the dispersion relation reaches $\operatorname{Re}\omega=0$ first at $l = 32/3$, attained at the wavenumber $k = 1/(2\sqrt6)$; for one-dimensional perturbations ($k=0$) the oscillatory threshold is $l = 4(1+\sqrt3)$.

## Context

This theorem explains why lean hydrogen flames, whose deficient reactant diffuses fast, break into cells, and it is the origin of the Kuramoto–Sivashinsky equation as a flame-front model. The oscillatory branch for large positive $l$ describes pulsating flames.

## Depends on

None.

## Proof depends on

None.

## Expansion

For (i), perturb the front by $A e^{\omega t + i\mathbf{k}\cdot\mathbf{y}}$, solve the constant-coefficient linear ODEs on each side with the roots $(1\pm\Gamma)/2$ selected by boundedness, use resonance to obtain the particular solution $x e^{(1+\Gamma)x/2}$ for $H$ on the fresh side, and impose the four linearized jump conditions; eliminating the amplitudes gives the stated relation. Part (ii) is a power-series expansion of the root branch through $\omega = \sigma_1 k^2 + \sigma_2 k^4$, giving $\sigma_1 = -(1+l/2)$ after shifting and $\sigma_2 = (l-6)l^2/8$. Part (iii) requires the solvability conditions of the multiple-scale hierarchy for the free-boundary problem; it is a formal asymptotic derivation, with rigorous justification available only in restricted settings. Part (iv) is a root-locus computation for purely imaginary $\omega$. Prerequisites are a precise linearization of the free-boundary problem with front-fixing coordinates, analytic dependence of the root branch on $k^2$, and a Fredholm alternative for the inner linear operators.

## Sources

- [G. I. Sivashinsky, Diffusional-thermal theory of cellular flames, Combust. Sci. Technol. 15 (1977) 137–145](https://doi.org/10.1080/00102207708946779)
