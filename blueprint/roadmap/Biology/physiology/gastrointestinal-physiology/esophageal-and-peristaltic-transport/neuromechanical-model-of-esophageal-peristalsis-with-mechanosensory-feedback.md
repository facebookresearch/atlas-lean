# Components of a neuromechanical model of esophageal peristalsis with mechanosensory feedback

This page states the components of a model in which Elisha, Halder, Liu, Carlson, Kahrilas, Pandolfino and
Patankar couple one-dimensional flow in a fluid-filled
esophageal tube of length $L > 0$, closed at both ends, to a chain of $N\ge1$ Wilson–Cowan oscillators at uniformly spaced
positions $x_1, \dots, x_N\in[0,L]$ along it, indexed from the rostral end. The tube has cross-sectional area $A(x, t) > 0$, mean axial
velocity $u(x, t)$ and pressure $P(x, t)$, with fluid density $\rho > 0$ and viscosity $\mu > 0$, and obeys

$$\frac{\partial A}{\partial t} + \frac{\partial (Au)}{\partial x} = 0, \qquad \frac{\partial u}{\partial t} + u\frac{\partial u}{\partial x} = -\frac{1}{\rho}\frac{\partial P}{\partial x} - \frac{8\pi\mu u}{\rho A}, \qquad P = K_e\left(\frac{A}{A_o\theta} - 1\right) + P_o,$$

with tube stiffness $K_e$ (assumed nonzero here, as the boundary condition below needs), undeformed reference area $A_o > 0$, constant external pressure $P_o$, and a muscle activation factor $\theta>0$
that scales the reference area. As explicit page domains, take $\tau_E,\tau_I,\tau_\theta>0$ and $0<\theta_o<1$; all other
coefficients are fixed finite real parameters. The continuum activation $\theta(x,t)>0$ is supplied where a continuum
component is evaluated, not inferred by an unspecified interpolation. Oscillator $i$ has excitatory and inhibitory activities $E_i$ and $I_i$,

$$\tau_E\dot E_i = -E_i + (1 - E_i)\,\sigma_E[aE_i + bE_{i-1} - eI_i - dI_{i-1} + S_{E,i}], \qquad \tau_I\dot I_i = -I_i + (1 - I_i)\,\sigma_I[cE_i - fI_i + S_{I,i}],$$

with the two $i-1$ terms omitted for the oscillator at the rostral end (the source sets $b=d=0$ there), and the shifted sigmoids

$$\sigma_{E/I}[x] = \frac{1}{1 + \exp[-\lambda_{E/I}(x - \phi_{E/I})]} - \frac{1}{1 + \exp(\lambda_{E/I}\phi_{E/I})}.$$

Distension-sensitive mechanoreceptors respond to the strain above a threshold $\hat\alpha$ relative to the activated
reference area, $h(x) = \max[A(x, t)/(A_o\theta(x, t)) - \hat\alpha, 0]$, and feed the oscillators through

$$S_{E,i} = w_E\,\sigma_S\!\left[\int_{x_i}^{L} h(y)\,\beta_E(x_i - y)\,dy\right], \qquad S_{I,i} = w_I\,\sigma_S\!\left[\int_0^{x_i} h(y)\,\beta_I(x_i - y)\,dy\right],$$

with $\sigma_S[x] = \tanh(g_S x)$, $\beta_E(x) = 0.5 + 0.5\tanh(g_E(x + x_s))$ and $\beta_I = 1$. The muscle activation at oscillator $i$ obeys

$$\tau_\theta\dot\theta_i = 1 - \theta_i - \sigma_\theta[E_i - \hat E], \qquad \sigma_\theta[x] = 0.5\big[1 - \theta_o + (1 - \theta_o)\tanh(g_\theta x)\big],$$

with excitatory threshold $\hat E$ and maximum contraction strength $\theta_o$. The fluid starts at rest with a uniform area, whose value is
left as a parameter here (the source prints the dimensionless initial area as $\mathrm{Volume}/A_o$, which is not dimensionless,
and that value is not adopted); the neural system starts at rest, $E_i = I_i = 0$ and $\theta_i = 1$; the tube is closed, $u = 0$ at $x = 0$ and $x = L$, and the
area satisfies $\partial_x(A/\theta) = 0$ at both ends, which follows from the momentum equation and the tube law where
$u = 0$, because $K_e \ne 0$. The activation is computed only at the oscillator positions, $\theta(x_i, t) = \theta_i(t)$, and the source, which solves the
flow on the same nodes by finite differences, does not define $\theta$, and hence the tube law and the receptor signal $h$,
between them. The components above are each precisely defined, but they do not form a complete continuum definition of the
coupled model; the source's coupled system is its spatially discretized form.

## Depends on

- [Wilson–Cowan neural population model](../../../mathematical-neuroscience/wilson-cowan-neural-population-model/README.md), for the excitatory–inhibitory population equations, here coupled along a chain with shifted sigmoids

## Proof depends on

## Sources

- G. Elisha, S. Halder, X. Liu, D. A. Carlson, P. J. Kahrilas, J. E. Pandolfino, N. A. Patankar, "Modeling based insights into mechanical dysfunction in esophageal motility disorders", *PLOS Computational Biology* 21(12) (2025), e1013778, Methods ("Body mechanics and fluid equations", "Neural circuitry", "Initial and boundary conditions"), Eqs. (1)–(8) and (16)–(19), <https://doi.org/10.1371/journal.pcbi.1013778>; equations read from the JATS MathML of the PubMed Central copy.
