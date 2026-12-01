# Diósi–Penrose gravitational self-energy of a superposition

**Definition.** For two mass densities $\rho_1, \rho_2 \ge 0$ in $L^1 \cap L^2(\mathbb{R}^3)$ of equal total mass, the Diósi–Penrose energy is $E_\Delta = \tfrac{G}{2} D(\rho_1 - \rho_2, \rho_1 - \rho_2)$, the magnitude of the Newtonian gravitational self-energy $-\tfrac{G}{2} D(\rho_1 - \rho_2, \rho_1 - \rho_2)$ of their difference. Diósi and Penrose propose that a superposition of the two mass configurations has, when the densities differ, a characteristic decay time of order $\hbar / E_\Delta$.

**Definition.** Let $\rho_1, \rho_2 \ge 0$ be in $L^1 \cap L^2(\mathbb{R}^3)$ with $\int \rho_1 = \int \rho_2$, and let $D$ be the Newtonian interaction energy of [positivity of the Newtonian interaction energy](newtonian-interaction-energy-positive.md). The Diósi–Penrose energy of the pair is

$$
E_\Delta(\rho_1, \rho_2) = \frac{G}{2}\, D(\rho_1 - \rho_2,\ \rho_1 - \rho_2) = \frac{1}{8\pi G} \int_{\mathbb{R}^3} |\nabla (\Phi_1 - \Phi_2)|^2\, dx ,
$$

where $\Phi_i$ is the Newtonian potential of $\rho_i$, $\Delta \Phi_i = 4\pi G \rho_i$, $\Phi_i \to 0$ at infinity. By that page $E_\Delta \ge 0$, with $E_\Delta = 0$ exactly when $\rho_1 = \rho_2$ almost everywhere.

The associated proposal, a physical conjecture and not a theorem, is that a quantum superposition of two states whose mass distributions are $\rho_1$ and $\rho_2$ with distinct densities decays, reducing to one of them, with mean lifetime $\tau \approx \hbar / E_\Delta$.

## Depends on

- [Positivity of the Newtonian interaction energy](newtonian-interaction-energy-positive.md)

## Proof depends on

None.

## Expansion

The two expressions agree because $\int |\nabla \Phi|^2 = -\int \Phi\, \Delta \Phi = 4\pi G^2 D(\rho, \rho)$ for $\rho = \rho_1 - \rho_2$. Diósi's account of the heuristic arguments writes $E_\Delta$ as $G\, D(\rho_1 - \rho_2, \rho_1 - \rho_2)$ times a numerical constant that the heuristics leave unspecified, and the semiclassical model of Tilloy and Diósi fixes that constant to $1/2$, the normalization used here. For point masses $D$ diverges, so a model must also say how mass is smeared: Diósi notes that a phenomenological short-length regulator might be needed, while Penrose avoids the divergence differently. Penrose's argument starts from the absence of a single notion of stationarity for a superposition of two spacetime geometries; the Schrödinger–Newton equation, whose ground state is described on the page for [Schrödinger–Newton states](choquard-ground-state.md), appears in his papers on this proposal. Experimental tests constrain the parameter-free version: an underground search for the spontaneous radiation predicted by one form of the Diósi–Penrose dynamics reported bounds that exclude its natural parameter-free choice. The proposal remains a speculative model of state reduction.

## Sources

- L. Diósi, "A universal master equation for the gravitational violation of quantum mechanics", Physics Letters A 120 (1987), 377–381. https://doi.org/10.1016/0375-9601(87)90681-5
- L. Diósi, "Models for universal reduction of macroscopic quantum fluctuations", Physical Review A 40 (1989), 1165–1174. https://doi.org/10.1103/PhysRevA.40.1165
- L. Diósi, "On the conjectured gravity-related collapse rate $E_\Delta/\hbar$ of massive quantum superpositions", AVS Quantum Science 4 (2022), 015605; arXiv:2111.04604v2, Section I, equation (2); Section II, equations (4)–(6); Section IV.A; Section V. https://doi.org/10.1116/5.0077919
- R. Penrose, "On gravity's role in quantum state reduction", General Relativity and Gravitation 28 (1996), 581–600. https://doi.org/10.1007/BF02105068
- V. Moroz and J. Van Schaftingen, "A guide to the Choquard equation", Journal of Fixed Point Theory and Applications 19 (2017), 773–813; arXiv:1606.02158v1, Section 2.1. https://doi.org/10.1007/s11784-016-0373-1
- S. Donadi, K. Piscicchia, C. Curceanu, L. Diósi, M. Laubenstein and A. Bassi, "Underground test of gravity-related wave function collapse", Nature Physics 17 (2021), 74–78; arXiv:2111.13490v1, abstract. https://doi.org/10.1038/s41567-020-1008-4
