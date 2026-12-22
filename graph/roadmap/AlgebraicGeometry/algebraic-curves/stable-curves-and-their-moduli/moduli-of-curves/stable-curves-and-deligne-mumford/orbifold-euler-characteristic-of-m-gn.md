# Harer–Zagier orbifold Euler characteristic of $\mathcal{M}_{g,n}$

For all $g \ge 1$ and $n \ge 1$, the orbifold Euler characteristic of the open moduli stack $\mathcal{M}_{g,n}(\mathbb{C})$ is given by the Harer–Zagier formula in terms of Bernoulli numbers $B_{2g}$ and Riemann zeta values $\zeta(1 - 2g) = -B_{2g}/(2g)$.

Let $\chi^{\mathrm{orb}}(\mathcal{M}_{g,n})$ denote the virtual (orbifold) Euler characteristic of the mapping class group $\Gamma_{g,n}$ (equivalently, the alternating sum of weighted cell counts in a finite-stabilizer orbicell decomposition of $\mathcal{M}_{g,n}$). Harer and Zagier proved:

1. for $g = 0$ and $n \ge 3$, $\chi(\mathcal{M}_{0,n}) = (-1)^{n-3} (n - 3)!$;
2. for $g \ge 1$ and $n = 1$,

$$\chi^{\mathrm{orb}}(\mathcal{M}_{g,1}) = \zeta(1 - 2g) = -\frac{B_{2g}}{2g},$$

and for $g \ge 2$ with $n = 0$, $\chi^{\mathrm{orb}}(\mathcal{M}_g) = \frac{B_{2g}}{2g(2g - 2)} = \frac{\zeta(1 - 2g)}{2 - 2g}$;
3. for all $g \ge 1$ and $n \ge 1$, the forgetful fibration $\mathcal{M}_{g,n+1} \to \mathcal{M}_{g,n}$ with fibre of Euler characteristic $2 - 2g - n$ yields

$$\chi^{\mathrm{orb}}(\mathcal{M}_{g,n}) = (-1)^{n} \frac{(2g + n - 3)!}{(2g - 2)!} \frac{B_{2g}}{2g}.$$

For example, at $(g, n) = (1, 1)$ this evaluates to $(-1)^1 \frac{B_2}{2} = -\frac{1}{12}$ (matching the orbifold Euler characteristic of $\mathcal{M}_{1,1} = [\mathbb{H}/\operatorname{SL}_2(\mathbb{Z})]$: $-\frac{1}{2} + \frac{1}{4} + \frac{1}{6} = -\frac{1}{12}$).

## Depends on

- [Deligne–Mumford–Knudsen compactification $\overline{\mathcal{M}}_{g,n}$](deligne-mumford-stack-of-stable-curves.md)

## Proof depends on

- [Deligne–Mumford–Knudsen compactification $\overline{\mathcal{M}}_{g,n}$](deligne-mumford-stack-of-stable-curves.md)
- [Structure and generic $\mathbb{Z}/2$ stabilizer of $\overline{\mathcal{M}}_{1,1}$](genus-one-moduli-stack-mbar-1-1.md)
- [Linear chord diagrams are counted by the Harer–Zagier series](../../../../../Combinatorics/set-partitions/genus-of-a-set-partition/chord-series-eq-chord-formula.md)

## Expansion

This node is still to be expanded into modular steps:

- Harer's orbicell decomposition of $\mathcal{M}_{g,1} \times \mathbb{R}_{>0}$ via metric fatgraphs (ribbon graphs) with one boundary component (Harer–Zagier 1986, §1);
- Penner's / Harer–Zagier Gaussian matrix integral computing the generating function of genus-$g$ one-face gluings of a $2n$-gon and its closed form via the Harer–Zagier polynomial (Harer–Zagier 1986, §2–§3);
- the multiplicative fibration recurrence $\chi^{\mathrm{orb}}(\mathcal{M}_{g,n+1}) = (2 - 2g - n)\chi^{\mathrm{orb}}(\mathcal{M}_{g,n})$ extending $(g, 1)$ to all $n \ge 1$ and $n = 0$ ($g \ge 2$).

## Sources

- J. Harer and D. Zagier, *The Euler characteristic of the moduli space of curves*, Invent. Math. 85 (1986), Main Theorem, pp. 457–485, [https://doi.org/10.1007/BF01390325](https://doi.org/10.1007/BF01390325).
- R. C. Penner, *Perturbative series and the moduli space of Riemann surfaces*, J. Differential Geom. 27 (1988), §5, pp. 35–53, [https://doi.org/10.4310/jdg/1214441648](https://doi.org/10.4310/jdg/1214441648).
