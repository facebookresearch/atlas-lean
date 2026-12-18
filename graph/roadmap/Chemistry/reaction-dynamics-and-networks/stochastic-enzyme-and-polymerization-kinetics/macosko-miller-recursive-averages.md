# Macosko-Miller Recursive Average Molecular Weight Theorem

A recursive expected-weight argument for ideal nonlinear step-growth polymerization yields closed forms for the weight-average molecular weight; for $A_f$ homopolymerization at conversion $\alpha$ it gives $M_w = M_A(1+\alpha)/(1 - (f-1)\alpha)$, which diverges exactly at the gel conversion.

Model. Work in the ideal tree statistics of [Flory-Stockmayer Molecular Size Distribution of A_f Polycondensation](stockmayer-af-size-distribution.md): equal reactivity, groups reacted independently, no intramolecular cycles, and condensate mass neglected. The weight-average molecular weight $M_w$ is the expected molecular weight of the molecule containing a unit chosen at random with probability proportional to its mass.

Theorem ($A_f$). For $A_f$ monomers of molar mass $M_A > 0$, $f \ge 2$, and conversion $0 \le \alpha < 1/(f-1)$,

$$
M_w = M_A\, \frac{1 + \alpha}{1 - (f-1)\alpha},
$$

and $M_w \to \infty$ as $\alpha \to 1/(f-1)^{-}$, the Flory–Stockmayer gel conversion.

Theorem ($A_f + B_g$). Let $N_A$ monomers $A_f$ of molar mass $M_A$ react with $N_B$ monomers $B_g$ of molar mass $M_B$, with $f, g \ge 2$, by $\mathrm{A}$–$\mathrm{B}$ bonds only. Let $p_A, p_B \in [0,1]$ be the fractions of reacted $\mathrm{A}$ and $\mathrm{B}$ groups, so that $N_A f p_A = N_B g p_B$, and let $m_A = N_A M_A/(N_A M_A + N_B M_B)$ and $m_B = 1 - m_A$ be the mass fractions. If $\Delta = 1 - (f-1)(g-1)p_A p_B > 0$, then

$$
M_w = m_A\bigl(M_A + f\, a\bigr) + m_B\bigl(M_B + g\, b\bigr), \qquad a = \frac{p_A M_B + (g-1)p_A p_B M_A}{\Delta}, \qquad b = \frac{p_B M_A + (f-1)p_A p_B M_B}{\Delta},
$$

and $M_w \to \infty$ as $(f-1)(g-1)p_A p_B \to 1^{-}$, which is the Flory–Stockmayer gel condition for this system.

## Context

The Macosko–Miller method replaced the combinatorial bookkeeping of Flory and Stockmayer with a short conditional-expectation recursion, and it is now the standard way to compute average molecular weights and gel points of network-forming formulations.

## Depends on

- [Flory-Stockmayer Molecular Size Distribution of A_f Polycondensation](stockmayer-af-size-distribution.md)

## Proof depends on

- [Flory-Stockmayer Molecular Size Distribution of A_f Polycondensation](stockmayer-af-size-distribution.md)

## Expansion

For a randomly chosen group, let $W^{\mathrm{out}}$ be the weight found by looking out from that group along its bond, and $W^{\mathrm{in}}$ the weight found looking into its unit through the other groups; in the tree model these satisfy, in expectation, $\mathbb{E}W^{\mathrm{out}} = \alpha\, \mathbb{E}W^{\mathrm{in}}$ and $\mathbb{E}W^{\mathrm{in}} = M_A + (f-1)\mathbb{E}W^{\mathrm{out}}$, so $\mathbb{E}W^{\mathrm{out}} = \alpha M_A/(1 - (f-1)\alpha)$ and $M_w = M_A + f\, \mathbb{E}W^{\mathrm{out}}$, which simplifies to the stated formula. The $A_f + B_g$ case uses the analogous two-equation linear system $a = p_A(M_B + (g-1)b)$, $b = p_B(M_A + (f-1)a)$ for the expected out-weights $a$ from $\mathrm{A}$ groups and $b$ from $\mathrm{B}$ groups, solved by Cramer's rule with determinant $\Delta$. The key missing sub-lemma is that in the ideal tree model the expectations exist and satisfy these recursions when the branching process is subcritical, which follows from the total-progeny expectation of a multitype Galton–Watson tree with mean matrix of spectral radius $\sqrt{(f-1)(g-1)p_A p_B} < 1$. Consistency with the explicit distribution of the linked page is the identity $\sum_x x\, w_x = (1+\alpha)/(1 - (f-1)\alpha)$.

## Sources

- C. W. Macosko and D. R. Miller, A new derivation of average molecular weights of nonlinear polymers, Macromolecules 9 (1976), 199-206. [doi:10.1021/ma60050a003](https://doi.org/10.1021/ma60050a003)
