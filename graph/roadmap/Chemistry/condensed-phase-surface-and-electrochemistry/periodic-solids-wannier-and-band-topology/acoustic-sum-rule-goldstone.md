# Acoustic Sum Rule and Vanishing Acoustic Phonon Frequencies at q = 0

Translational invariance of a crystal's energy forces the force constants to sum to zero, so the dynamical matrix at zero wavevector annihilates rigid translations and exactly d acoustic phonon branches vanish at least linearly as the wavevector goes to zero.

Let $\Gamma \subset \mathbb{R}^d$ be a Bravais lattice with points $\mathbf{R}_l$, let the crystal have $n \ge 1$ atoms per cell with masses $M_\kappa > 0$, $\kappa = 1,\dots,n$, and let $\Phi_{\alpha\beta}(l\kappa, l'\kappa') \in \mathbb{R}$ be harmonic force constants satisfying:

1. symmetry: $\Phi_{\alpha\beta}(l\kappa, l'\kappa') = \Phi_{\beta\alpha}(l'\kappa', l\kappa)$;
2. lattice periodicity: $\Phi_{\alpha\beta}(l\kappa, l'\kappa') = \Phi_{\alpha\beta}(0\kappa, (l'-l)\kappa')$;
3. short range: $\sum_{l'}(1 + \lvert\mathbf{R}_{l'}\rvert^2)\,\lvert\Phi_{\alpha\beta}(0\kappa, l'\kappa')\rvert < \infty$ for all $\kappa,\kappa',\alpha,\beta$;
4. translational invariance: $\Phi$ is the Hessian at equilibrium of a potential energy whose forces are unchanged by a rigid translation of all atoms, i.e. $\sum_{l'}\sum_{\kappa'}\sum_{\beta}\Phi_{\alpha\beta}(l\kappa, l'\kappa')\,c_\beta = 0$ for every $\mathbf{c} \in \mathbb{R}^d$; equivalently, the acoustic sum rule

    $$
    \sum_{l'}\sum_{\kappa'=1}^{n}\Phi_{\alpha\beta}(l\kappa, l'\kappa') = 0 \quad \text{for all } l, \kappa, \alpha, \beta .
    $$

    Define the dynamical matrix $D(\mathbf{q})$, a Hermitian $dn \times dn$ matrix, by

    $$
    D_{\kappa\alpha,\kappa'\beta}(\mathbf{q}) = \frac{1}{\sqrt{M_\kappa M_{\kappa'}}}\sum_{l'}\Phi_{\alpha\beta}(0\kappa, l'\kappa')\,e^{i\mathbf{q}\cdot\mathbf{R}_{l'}},
    $$

    and let $0 \le \omega_1(\mathbf{q})^2 \le \dots \le \omega_{dn}(\mathbf{q})^2$ be its eigenvalues, assuming dynamical stability, $D(\mathbf{q}) \ge 0$ for all $\mathbf{q}$. Then:

1. the $d$ vectors $e^{(\beta)}_{\kappa\alpha} = \sqrt{M_\kappa}\,\delta_{\alpha\beta}$, $\beta = 1,\dots,d$, lie in $\ker D(\mathbf{0})$, so $\omega_1(\mathbf{0}) = \dots = \omega_d(\mathbf{0}) = 0$;
2. there is $C < \infty$ with $\omega_j(\mathbf{q}) \le C\lvert\mathbf{q}\rvert$ for $j = 1,\dots,d$ and all $\mathbf{q}$;
3. if $\dim\ker D(\mathbf{0}) = d$, then $\omega_{d+1}(\mathbf{q})$ is bounded below by a positive constant near $\mathbf{q} = \mathbf{0}$, so exactly $d$ branches are acoustic.

Moreover, in an insulator whose macroscopic polarization $\mathbf{P}$ is a differentiable function of the sublattice displacements $\mathbf{u}_\kappa$ and is unchanged by rigid translations, the Born effective charges $Z^{\ast}_{\kappa,\alpha\beta} = \frac{\Omega}{e}\,\partial P_\alpha/\partial u_{\kappa\beta}$ (with $\Omega$ the cell volume) satisfy the charge-neutrality sum rule $\sum_{\kappa=1}^{n} Z^{\ast}_{\kappa} = 0$.

## Context

Acoustic phonons are the Goldstone modes of the spontaneously broken translational symmetry of a crystal. The acoustic and charge-neutrality sum rules are imposed on computed force constants and effective charges in every ab initio lattice-dynamics calculation, since numerical errors otherwise produce spurious soft or imaginary acoustic frequencies.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part 1 is a direct computation: $\sum_{\kappa'\beta}D_{\kappa\alpha,\kappa'\beta}(\mathbf{0})\sqrt{M_{\kappa'}}\delta_{\beta\gamma} = M_\kappa^{-1/2}\sum_{l'\kappa'}\Phi_{\alpha\gamma}(0\kappa,l'\kappa') = 0$. By the moment condition, $D$ is $C^2$ in $\mathbf{q}$. Writing $D(\mathbf{q}) = D(\mathbf{0}) + D_1(\mathbf{q}) + O(\lvert\mathbf{q}\rvert^2)$, stability forces the compression of the linear term $D_1$ to $\operatorname{span}\{e^{(\beta)}\}$ to vanish, since otherwise a Hermitian first-order shift with zero trace would produce a negative eigenvalue for small $\mathbf{q}$; the min-max principle with the trial space $\operatorname{span}\{e^{(\beta)}\}$ then gives $\omega_j(\mathbf{q})^2 \le C^2\lvert\mathbf{q}\rvert^2$. Part 3 follows from continuity of eigenvalues. The charge-neutrality rule follows by differentiating $\mathbf{P}(\mathbf{u} + \mathbf{c}) = \mathbf{P}(\mathbf{u})$ in $\mathbf{c}$. Prerequisites include Fourier series with moment bounds, eigenvalue perturbation for Hermitian matrices, and the min-max principle.

## Sources

- [R. M. Pick, M. H. Cohen, R. M. Martin, Microscopic theory of force constants in the adiabatic approximation, Phys. Rev. B 1 (1970) 910–920](https://doi.org/10.1103/PhysRevB.1.910)
- [J. Goldstone, A. Salam, S. Weinberg, Broken symmetries, Phys. Rev. 127 (1962) 965–970](https://doi.org/10.1103/PhysRev.127.965)
