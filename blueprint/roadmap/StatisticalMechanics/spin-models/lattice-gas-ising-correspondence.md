# Lattice gas and Ising model correspondence

A lattice gas of particles with nearest-neighbour attraction on a finite graph is an Ising model in disguise: writing occupation numbers as $n_x = (1 + \sigma_x)/2$ turns its grand partition function into an Ising partition function times an explicit factor, with the chemical potential acting as a magnetic field.

Let $G = (V, E)$ be a finite simple graph with $V\ne\varnothing$, $d_x$ the degree of $x \in V$, and let $\varepsilon, \mu \in \mathbb{R}$ and $\beta > 0$. A lattice-gas configuration is $n \in \{0, 1\}^V$, with energy $-\varepsilon \sum_{\{x, y\} \in E} n_x n_y$ and particle number $\sum_{x} n_x$, and the grand partition function is

$$
\Xi = \sum_{n \in \{0, 1\}^V} \exp\Big( \beta \varepsilon \sum_{\{x, y\} \in E} n_x n_y + \beta \mu \sum_{x \in V} n_x \Big) .
$$

For $\sigma \in \{-1, 1\}^V$ let $H^{\mathrm{Is}}(\sigma) = -J \sum_{\{x, y\} \in E} \sigma_x \sigma_y - \sum_{x} h_x \sigma_x$ and $Z^{\mathrm{Is}} = \sum_\sigma e^{-\beta H^{\mathrm{Is}}(\sigma)}$.

1. With $J = \varepsilon/4$, $h_x = \mu/2 + \varepsilon d_x / 4$ and $C = \varepsilon |E| / 4 + \mu |V| / 2$,

    $$
    \Xi = e^{\beta C} Z^{\mathrm{Is}} .
    $$

2. Let the grand-canonical lattice-gas measure give $n$ the probability $\Xi^{-1}\exp\big(\beta\varepsilon\sum_{\{x,y\}\in E}n_xn_y + \beta\mu\sum_xn_x\big)$, and the Ising Gibbs measure give $\sigma$ the probability $e^{-\beta H^{\mathrm{Is}}(\sigma)}/Z^{\mathrm{Is}}$, with the couplings of part 1. Under the bijection $n_x = (1 + \sigma_x)/2$ the first measure is the image of the second, so $\langle n_x \rangle = (1 + \langle \sigma_x \rangle)/2$ and $\langle n_x n_y \rangle - \langle n_x \rangle \langle n_y \rangle = \tfrac14 \big( \langle \sigma_x \sigma_y \rangle - \langle \sigma_x \rangle \langle \sigma_y \rangle \big)$.
3. If $G$ is $q$-regular, the field is uniform, $h = \mu/2 + q\varepsilon/4$, and it vanishes exactly at $\mu = -q\varepsilon/2$. The pressure $p = (\beta|V|)^{-1}\ln\Xi$ and the density $\rho = |V|^{-1}\sum_x \langle n_x \rangle$ are $p = \varepsilon q / 8 + \mu/2 + (\beta |V|)^{-1} \ln Z^{\mathrm{Is}}$ and $\rho = (1 + m)/2$, with $m$ the Ising magnetization per site.

For an attractive gas, $\varepsilon > 0$, the coupling $J$ is ferromagnetic, the line $\mu = -q\varepsilon/2$ is the particle–hole symmetric line, and a jump of the magnetization across zero field below the Curie temperature becomes, in the infinite-volume limit, a jump of density from gas to liquid: the liquid–gas coexistence curve.

## Depends on

- [Ising Hamiltonian on a finite graph](ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/hamiltonian.md): on a $q$-regular graph with $\varepsilon \neq 0$, $H^{\mathrm{Is}} = J\,H$ with $J = \varepsilon/4$ and $H$ that unit-coupling Hamiltonian in the uniform field $h/J$, where $h = \mu/2 + q\varepsilon/4$
- [Ising partition function](ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/ising-z.md): in that case $Z^{\mathrm{Is}}$ is that partition function with $\beta$ replaced by $\beta J$ and the field by $h/J$

## Proof depends on

None.

## Expansion

Substitute $n_x n_y = \tfrac14 (1 + \sigma_x + \sigma_y + \sigma_x \sigma_y)$ and $n_x = \tfrac12 (1 + \sigma_x)$; the sum over edges of $\sigma_x + \sigma_y$ equals $\sum_x d_x \sigma_x$. This gives, term by term, $\beta \varepsilon \sum_E n_x n_y + \beta \mu \sum_V n_x = \beta C - \beta H^{\mathrm{Is}}(\sigma)$, which is part 1, and the equality of Boltzmann weights gives part 2. Part 3 is part 1 with $d_x = q$, $|E| = q|V|/2$. Arovas (Sec. 7.2) writes the same substitution $\sigma = 2n - 1$ for a general pair potential $V$, with couplings $-V/4$ and field $\tfrac12 k_BT\ln\xi - \tfrac14\sum' V$; nearest-neighbour $V = -\varepsilon$ and $\xi = e^{\beta\mu}$ (the momentum factor absorbed into $\mu$) give the couplings of part 1. The thermodynamic consequences need the infinite-volume theory of the Ising model, for instance [the Curie–Weiss magnet](curie-weiss-mean-field-magnet.md) in mean field or the exact two-dimensional results of the graph's statistical mechanics.

## Sources

- T. D. Lee and C. N. Yang, "Statistical Theory of Equations of State and Phase Transitions. II. Lattice Gas and Ising Model", *Physical Review* 87 (1952), 410–419. [doi:10.1103/PhysRev.87.410](https://doi.org/10.1103/PhysRev.87.410)
- D. Arovas, *Thermodynamics and Statistical Mechanics*, Sec. 7.2, "Fluids, Magnets, and the Ising Model": the lattice-gas Hamiltonian, its Ising form with $\sigma = 2n - 1$, the couplings and field, and the correspondence of the liquid–gas and magnetic phase diagrams. [LibreTexts edition](https://phys.libretexts.org/Bookshelves/Thermodynamics_and_Statistical_Mechanics/Thermodynamics_and_Statistical_Mechanics_(Arovas)/07%3A_Mean_Field_Theory_of_Phase_Transitions/7.02%3A_Fluids_Magnets_and_the_Ising_Model)
- L. Susskind, The Theoretical Minimum, Statistical Mechanics (Spring 2013), lecture 10, "Liquid-gas phase transition". [lecture page](https://theoreticalminimum.com/courses/statistical-mechanics/2013/spring/lecture-10)
