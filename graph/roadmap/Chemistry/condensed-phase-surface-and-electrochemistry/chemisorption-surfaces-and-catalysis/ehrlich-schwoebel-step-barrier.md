# Ehrlich–Schwoebel Step-Edge Barrier and Uphill Current Instability

In the Burton–Cabrera–Frank terrace model, a step-edge barrier making attachment from above slower than from below produces a net uphill adatom current during growth; it stabilizes equally spaced step trains against bunching and, through the same uphill current, destabilizes a flat surface into mounds.

**Terrace problem.** Let a terrace occupy $0<x<\ell$ on a surface descending in the $+x$ direction, so the step at $x=0$ is ascending (adatoms attach from below with kinetic coefficient $k_+>0$) and the step at $x=\ell$ is descending (attachment from above with $k_->0$). With deposition flux $F>0$, diffusion constant $D>0$, no desorption and equilibrium adatom density $n_{eq}$ at both steps, the quasi-static adatom density solves

$$
Dn''+F=0,\qquad Dn'(0)=k_+\big(n(0)-n_{eq}\big),\qquad -Dn'(\ell)=k_-\big(n(\ell)-n_{eq}\big).
$$

This problem has a unique solution, and the fraction of the deposited flux $F\ell$ captured by the ascending step is

$$
\varphi_+(\ell)=\frac{1+k_-\ell/(2D)}{1+k_-\ell/D+k_-/k_+}.
$$

The terrace-averaged adatom current $\bar j=-\frac{D}{\ell}\big(n(\ell)-n(0)\big)$ equals

$$
\bar j=-\frac{F\ell}{2}\,\frac{k_+-k_-}{k_++k_-+k_+k_-\ell/D},
$$

so the current is uphill ($\bar j<0$) if and only if $k_+>k_-$ (an Ehrlich–Schwoebel barrier), and vanishes for symmetric attachment.

**Step-train stability.** Let steps at positions $x_i(t)$, $i\in\mathbb{Z}$, bound terraces $\ell_i=x_{i+1}-x_i>0$, and let each step advance by capturing atoms of area $\Omega>0$:

$$
\dot x_i=\Omega F\big[\ell_i\varphi_+(\ell_i)+\ell_{i-1}\big(1-\varphi_+(\ell_{i-1})\big)\big].
$$

For the equally spaced train $\ell_i\equiv\ell$, a linear perturbation $\delta\ell_i\propto e^{iqi+\lambda t}$ with $q\in(0,2\pi)$ has

$$
\mathrm{Re}\,\lambda(q)=-\Omega F(1-\cos q)\,\frac{(k_+-k_-)(k_++k_-)}{(k_++k_-+k_+k_-\ell/D)^2},
$$

so the train is linearly stable against bunching if $k_+>k_-$, neutral if $k_+=k_-$, and unstable if $k_+<k_-$.

**Mound instability.** For a profile $h(x,t)$ evolving by $\partial_th=F-\partial_x\big[j(\partial_xh)\big]-\kappa\,\partial_x^4h$ with $\kappa\ge0$ and a $C^1$ slope-dependent current $j$ satisfying $j(0)=0$ and $j'(0)>0$ (uphill current at small slopes), the flat solution is linearly unstable: the mode $e^{iqx}$ grows at rate $j'(0)q^2-\kappa q^4$, which is positive for all $q\neq0$ if $\kappa=0$ and for $0<|q|<\sqrt{j'(0)/\kappa}$ if $\kappa>0$.

## Context

The step-edge barrier observed by Ehrlich and Hudda and analyzed by Schwoebel and Shipsey is a central kinetic effect in crystal growth and epitaxy. It explains why vicinal surfaces grow by stable step flow while singular surfaces roughen into mounds, the Villain instability.

## Depends on

None.

## Proof depends on

None.

## Expansion

The general solution is $n=-Fx^2/(2D)+Ax+B$, and the two Robin conditions form a linear system in $(A,B)$ whose determinant is positive, giving uniqueness and $DA=F\ell\varphi_+(\ell)$; the current formula follows from $\bar j=F\ell/2-DA$. For the step train, $\dot\ell_i=\dot x_{i+1}-\dot x_i$ with $g(\ell)=\ell\varphi_+(\ell)$ and $\ell-g(\ell)$ linearizes to $\mathrm{Re}\,\lambda=\Omega F(1-\cos q)(1-2g'(\ell))$, and differentiating $g(\ell)=\ell/2+\frac{\ell}{2}\frac{k_+-k_-}{k_++k_-+k_+k_-\ell/D}$ gives the stated sign. The mound statement is the Fourier analysis of the linearization $\partial_t\delta h=-j'(0)\partial_x^2\delta h-\kappa\partial_x^4\delta h$. The key analytical step is a derivation of a $C^1$ current with $j'(0)>0$ from the terrace model: the formula above tends to a nonzero constant as the slope tends to zero, so a regularization by island nucleation on wide terraces is required. The prerequisites are linear boundary-value problems, linear stability of lattice dynamical systems by discrete Fourier modes, and Fourier analysis of linear evolution equations.

## Sources

- [G. Ehrlich, F. G. Hudda, Atomic view of surface self-diffusion: tungsten on tungsten, J. Chem. Phys. 44 (1966) 1039–1049](https://doi.org/10.1063/1.1726787)
- [R. L. Schwoebel, E. J. Shipsey, Step motion on crystal surfaces, J. Appl. Phys. 37 (1966) 3682–3686](https://doi.org/10.1063/1.1707904)
