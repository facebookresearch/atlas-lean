# Integrality gaps of linear programming relaxations

Let $\mathcal{R}$ be the linear programming relaxation of an integer programming formulation $\mathcal{P}$ of a minimization problem. The *integrality gap* of $\mathcal{P}$ is the worst-case ratio, over all instances $I$ of the problem, of the value $\mathrm{OPT}_{\mathcal{P}}(I)$ of an optimal solution of the integer program to the value $\mathrm{OPT}_{\mathcal{R}}(I)$ of an optimal solution of its relaxation, that is, $\sup_I \mathrm{OPT}_{\mathcal{P}}(I)/\mathrm{OPT}_{\mathcal{R}}(I)$ over the instances $I$ with $\mathrm{OPT}_{\mathcal{R}}(I) > 0$ (so that the ratio is defined). An algorithm that outputs, on every such instance, a feasible solution of $\mathcal{P}$ of cost at most $\alpha \cdot \mathrm{OPT}_{\mathcal{R}}(I)$ shows that the gap is at most $\alpha$, since $\mathrm{OPT}_{\mathcal{P}}(I)$ is at most the cost of that solution.

## Sources

- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, [electronic edition](https://www.designofapproxalgs.com/book.pdf): Section 5.6, Definition 5.13 (p. 117) and the discussion after it (p. 118), and Section 7.1, the discussion of the integrality gap before Section 7.2 (p. 164), where the performance guarantee of an algorithm that compares its solution with the relaxation is an upper bound on the integrality gap.
