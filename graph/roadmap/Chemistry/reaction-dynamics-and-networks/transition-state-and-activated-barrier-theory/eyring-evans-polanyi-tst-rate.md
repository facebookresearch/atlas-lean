# Eyring–Evans–Polanyi Absolute Transition-State Rate Formula

For a classical system in canonical equilibrium, the one-way equilibrium flux through a dividing surface at a first-order saddle gives the rate $k_{\mathrm{TST}}=\frac{k_BT}{h}\frac{Q^{\ddagger}}{Q_R}e^{-E_0/k_BT}$; this is exact when no trajectory recrosses the surface and an upper bound on the true rate otherwise.

Let $n\ge 1$, let $m_1,\dots,m_n>0$ be masses, and let $V\in C^2(\mathbb{R}^n)$ be a potential that is bounded below, so that the Hamiltonian flow of $H(q,p)=\sum_{i=1}^{n}p_i^2/(2m_i)+V(q)$ on $\mathbb{R}^n\times\mathbb{R}^n$ is complete. Fix a temperature $T>0$, write $\beta=1/(k_BT)$ with Boltzmann constant $k_B>0$, and let $h>0$ be Planck's constant. Assume $V$ has a first-order saddle $q^{\ddagger}$ (a critical point whose Hessian is nondegenerate with exactly one negative eigenvalue), and choose Cartesian coordinates in which the dividing surface is the hyperplane $S=\{q:q_1=q_1^{\ddagger}\}$ through $q^{\ddagger}$, with reactant region $R=\{q:q_1 < q_1^{\ddagger}\}$ and product region $P=\{q:q_1>q_1^{\ddagger}\}$. Let $V_R=\min_{\overline{R}}V$ be attained at a point of $R$, put $E_0=V(q^{\ddagger})-V_R$, and assume $E_0>0$. Assume that

$$
Q_R=\frac{1}{h^n}\int_{R\times\mathbb{R}^n}e^{-\beta (H(q,p)-V_R)}\,dq\,dp
$$

is finite and positive and that

$$
Q^{\ddagger}=\frac{1}{h^{n-1}}\int_{\mathbb{R}^{n-1}\times\mathbb{R}^{n-1}}e^{-\beta (H^{\ddagger}(q',p')-V(q^{\ddagger}))}\,dq'\,dp'
$$

is finite, where $q'=(q_2,\dots,q_n)$, $p'=(p_2,\dots,p_n)$ and $H^{\ddagger}(q',p')=\sum_{i=2}^{n}p_i^2/(2m_i)+V(q_1^{\ddagger},q')$ is the Hamiltonian of the activated complex with the reaction-coordinate mode removed (for $n=1$ read $Q^{\ddagger}=1$). Define the transition-state rate as the canonical one-way flux from $R$ into $P$ across $S$ per unit reactant population,

$$
k_{\mathrm{TST}}=\frac{1}{h^nQ_R}\int_{\mathbb{R}^n\times\mathbb{R}^n}\delta(q_1-q_1^{\ddagger})\,\frac{p_1}{m_1}\,\theta(p_1)\,e^{-\beta (H(q,p)-V_R)}\,dq\,dp,
$$

where $\theta$ is the Heaviside function. Then the following hold.

1. Eyring–Evans–Polanyi formula: $k_{\mathrm{TST}}=\dfrac{k_BT}{h}\,\dfrac{Q^{\ddagger}}{Q_R}\,e^{-E_0/(k_BT)}$.
2. Free-energy form: with the free energy of activation defined by $\Delta G^{\ddagger}=E_0-k_BT\ln(Q^{\ddagger}/Q_R)$, one has $k_{\mathrm{TST}}=\dfrac{k_BT}{h}\,e^{-\Delta G^{\ddagger}/(k_BT)}$.
3. Upper bound and exactness: let $k$ be the exact classical rate, namely the same flux integral with the integrand multiplied by the indicator that the crossing at $(q,p)$ is the last crossing of $S$ by a trajectory that lies in $R$ at all sufficiently early times and in $P$ at all sufficiently late times. Then $k\le k_{\mathrm{TST}}$, with equality when almost every trajectory that meets $S$ crosses it exactly once (no recrossing).

In the semiclassical use of item 1, $Q^{\ddagger}$ and $Q_R$ are replaced by quantum partition functions whose energies are measured from the respective zero-point levels, and $E_0$ then denotes the zero-point-corrected barrier height; that replacement is a modelling convention and not part of the classical statement above.

## Context

Absolute rate theory converts a dynamical problem, the rate of an activated reaction, into an equilibrium statistical-mechanical one, a ratio of partition functions at the saddle and in the reactant well. It is the reference rate against which recrossing, friction and tunnelling corrections are measured.

## Depends on

None.

## Proof depends on

None.

## Expansion

Item 1 follows from Fubini's theorem: the momentum integral $\int_0^\infty (p_1/m_1)e^{-\beta p_1^2/(2m_1)}\,dp_1$ equals $k_BT$, the delta factor fixes $q_1=q_1^{\ddagger}$, and the remaining integral equals $h^{n-1}Q^{\ddagger}e^{-\beta E_0}$ after moving the energy origin from $V_R$ to $V(q^{\ddagger})$, which leaves the single factor $1/h$. Item 2 is algebra. Item 3 uses invariance of the canonical measure under the Hamiltonian flow: each reactive trajectory contributes exactly one last forward crossing, so the reactive flux is the forward flux restricted to a subset of the forward-crossing set, and the two coincide when there is no recrossing. Prerequisites are the canonical Gibbs measure and its invariance under a complete Hamiltonian flow, the flux measure induced on a hypersurface (the coarea formula, which supplies the factor $|\nabla s|$ for curved dividing surfaces $s(q)=0$), Gaussian moment integrals, and a measurable definition of reactive and recrossing trajectories.

## Sources

- H. Eyring, The Activated Complex in Chemical Reactions, J. Chem. Phys. 3 (1935) 107–115. [doi:10.1063/1.1749604](https://doi.org/10.1063/1.1749604)
- M. G. Evans and M. Polanyi, Some applications of the transition state method to the calculation of reaction velocities, especially in solution, Trans. Faraday Soc. 31 (1935) 875–894. [doi:10.1039/tf9353100875](https://doi.org/10.1039/tf9353100875)
