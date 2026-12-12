# Flory-Stockmayer Molecular Size Distribution of A_f Polycondensation

In ideal random polycondensation of $f$-functional monomers at extent of reaction $\alpha$, the weight fraction of $x$-mers has an explicit closed form; it sums to one up to the gel point $\alpha_c = 1/(f-1)$, and beyond it sums to the sol fraction given by the smallest root of an extinction equation.

Model (ideal tree statistics). Fix $f \ge 2$ and $\alpha \in [0,1]$ with $(f, \alpha) \ne (2, 1)$. Monomer units each carry $f$ equivalent groups $\mathrm{A}$; each group has reacted independently with probability $\alpha$ (equal reactivity), and each reacted group is bonded to a reacted group of a different unit, with no intramolecular cycles. Concretely, the molecule containing a distinguished unit is the cluster of the root in a Galton–Watson tree in which the root has a $\mathrm{Binomial}(f,\alpha)$ number of bonded neighbours and every other unit has a $\mathrm{Binomial}(f-1,\alpha)$ number of further neighbours; equivalently, it is the root cluster of independent bond percolation with parameter $\alpha$ on the infinite $f$-regular tree. The weight fraction $w_x$ of $x$-mers is the probability that this cluster has exactly $x$ units, all units having equal mass.

Theorem. For every integer $x \ge 1$,

$$
w_x = \frac{f\,(fx - x)!}{(x-1)!\,(fx - 2x + 2)!}\; \alpha^{x-1} (1 - \alpha)^{fx - 2x + 2} .
$$

Let $q \in [0,1]$ be the smallest root of the extinction equation $q = (1 - \alpha + \alpha q)^{f-1}$. Then

$$
\sum_{x \ge 1} w_x = (1 - \alpha + \alpha q)^{f},
$$

which equals $1$ if and only if $(f-1)\alpha \le 1$, that is, $\alpha \le \alpha_c = 1/(f-1)$. For $\alpha > \alpha_c$ (possible only when $f \ge 3$) one has $q < 1$, the same formula for $w_x$ gives the size distribution of the finite molecules (the sol), and the sol weight fraction is $w_s = (1 - \alpha + \alpha q)^f < 1$, the complement $1 - w_s$ being the gel fraction.

## Context

The Flory–Stockmayer theory is the classical mean-field theory of gelation in branched step-growth systems such as epoxies, polyurethanes and alkyd resins, predicting both the molecular size distribution and the critical conversion for network formation.

## Depends on

None.

## Proof depends on

None.

## Expansion

The probability that the root cluster has $x$ units is computed by counting the trees in which $x$ labelled units use $x-1$ bonds among their groups: each such configuration has probability $\alpha^{x-1}(1-\alpha)^{fx - 2(x-1)}$ for the $x-1$ reacted and $fx - 2x + 2$ unreacted groups, and the number of such configurations, by Lagrange inversion applied to the offspring generating function $(1 - \alpha + \alpha z)^{f-1}$ or by the cycle lemma, gives the combinatorial prefactor $f(fx - x)!/((x-1)!(fx - 2x + 2)!)$. The total probability of a finite cluster is the extinction probability of the Galton–Watson tree, which by the standard extinction theorem is $(1 - \alpha + \alpha q)^f$ with $q$ the smallest fixed point of the offspring generating function, and $q = 1$ exactly when the mean offspring $(f-1)\alpha$ is at most $1$. Prerequisites are the Galton–Watson extinction theorem, the Lagrange inversion formula (or hitting-time theorem) for total progeny, and the identification of the ideal polycondensation model with tree percolation; the post-gel interpretation is Flory's, and it differs from Stockmayer's alternative post-gel treatment, which keeps the sol distribution frozen at its critical form.

## Sources

- W. H. Stockmayer, Theory of molecular size distribution and gel formation in branched-chain polymers, J. Chem. Phys. 11 (1943), 45-55. [doi:10.1063/1.1723803](https://doi.org/10.1063/1.1723803)
