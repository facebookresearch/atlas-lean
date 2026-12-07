# Forced neural oscillator chain in the esophageal peristalsis model

Elisha, Halder and collaborators use a chain of excitatory–inhibitory neural oscillators to drive esophageal
muscle activation. This definition specifies that forced neural subsystem, not the coupled fluid-mechanical model.

Let $N\ge1$ and index the oscillators $i=1,\ldots,N$ from the rostral end. Supply continuous input functions
$S_{E,i},S_{I,i}:[0,T]\to\mathbb R$ for a fixed $T>0$. As page parameter restrictions, take
$\tau_E,\tau_I,\tau_\theta>0$ and $0<\theta_o<1$; all other coefficients below are fixed finite real numbers. Define the shifted sigmoids by

$$\sigma_{E/I}(z)=\frac{1}{1+\exp[-\lambda_{E/I}(z-\phi_{E/I})]}
-\frac{1}{1+\exp(\lambda_{E/I}\phi_{E/I})},$$

and the activation response by

$$\sigma_\theta(z)=\frac12\bigl[1-\theta_o+(1-\theta_o)\tanh(g_\theta z)\bigr].$$

The **forced neural oscillator chain** is the following initial-value problem for continuously differentiable
real functions $E_i,I_i,\theta_i$:

$$\tau_E\dot E_i=-E_i+(1-E_i)\sigma_E(aE_i+bE_{i-1}-eI_i-dI_{i-1}+S_{E,i}),$$

$$\tau_I\dot I_i=-I_i+(1-I_i)\sigma_I(cE_i-fI_i+S_{I,i}),\qquad
\tau_\theta\dot\theta_i=1-\theta_i-\sigma_\theta(E_i-\hat E),$$

$$E_i(0)=I_i(0)=0,\qquad\theta_i(0)=1.$$

For $i=1$, omit the terms $bE_{i-1}$ and $dI_{i-1}$, as in the source's rostral boundary convention.
The source obtains the inputs $S_{E,i},S_{I,i}$ from mechanosensory feedback; in this subsystem they are supplied.
No spatial interpolation or fluid boundary condition is part of this definition.

## Depends on

## Proof depends on

## Sources

- G. Elisha, S. Halder, X. Liu, D. A. Carlson, P. J. Kahrilas, J. E. Pandolfino, N. A. Patankar, "Modeling based insights into mechanical dysfunction in esophageal motility disorders", *PLOS Computational Biology* 21(12) (2025), e1013778, published version, Methods, "Neural circuitry", Eqs. (4)–(6), Eq. (8) and the following definition of $\sigma_\theta$; "Initial and boundary conditions", Eq. (17) and the rostral $b=d=0$ convention, <https://doi.org/10.1371/journal.pcbi.1013778>.
