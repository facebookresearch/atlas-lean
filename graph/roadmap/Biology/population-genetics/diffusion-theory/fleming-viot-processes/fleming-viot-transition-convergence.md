# Convergence of the Fleming–Viot transition law to the Dirichlet process

Let $E$ be a compact metric space with its Borel sigma-algebra, let $\theta>0$, and let $\nu_0$ be an atomless Borel probability measure on $E$. Equip the space $\mathcal P(E)$ of Borel probability measures on $E$ with the Borel sigma-algebra of the weak topology, the topology of convergence against continuous real-valued functions on $E$. Write $P_t(x,\cdot)$ for the time-$t$ law of the Fleming–Viot diffusion with parent-independent mutation toward $\nu_0$, with mutation parameter $\theta$, started at $x\in\mathcal P(E)$. Write $\Pi$ for the law on $\mathcal P(E)$ of the Dirichlet process with concentration $\theta$ and base probability measure $\nu_0$. For every $x\in\mathcal P(E)$,

$$
\lim_{t\to\infty}\sup_{B\in\mathcal B(\mathcal P(E))}\bigl|P_t(x,B)-\Pi(B)\bigr|=0,
$$

where $\mathcal B(\mathcal P(E))$ denotes the specified Borel sigma-algebra.

## Depends on

- [Fleming–Viot diffusion with parent-independent mutation](fleming-viot-diffusion-with-parent-independent-m.md)
- [Dirichlet process](../../../../Probability/bayesian-statistics/dirichlet-process/dirichlet-process.md)

## Proof depends on

- [Ethier–Griffiths transition function of the Fleming–Viot process](ethier-griffiths-transition-function.md)

## Sources

- O. Papaspiliopoulos, M. Ruggiero and D. Spanò, "Conjugacy properties of time-evolving Dirichlet and gamma random measures", Electronic Journal of Statistics 10 (2016), 3452–3489, doi:10.1214/16-EJS1194, arXiv:1607.02896v2, Section 1.4, equation (7); Section 2.1.2, equation (10) and the absorption argument on p. 15.
