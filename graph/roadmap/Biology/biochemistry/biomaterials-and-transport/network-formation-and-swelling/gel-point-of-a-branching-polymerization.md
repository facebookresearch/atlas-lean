# Gel point of a branching polymerization

In the Flory–Stockmayer branching tree model with branch units of functionality $f \ge 3$ and branching probability $\alpha \in [0, 1]$, the molecule containing a chosen branch unit is infinite with positive probability if and only if $\alpha$ strictly exceeds the critical gel point $\alpha_c = 1 / (f - 1)$.

**Setting.** Work in the [Flory–Stockmayer branching tree model of gelation](flory-stockmayer-branching-tree-model.md) with integer branch-unit functionality $f \ge 3$, branching probability $\alpha \in [0, 1]$, and open component $C(o)$ of a chosen root branch unit $o \in T_f$.

**Theorem.** Define the **critical gel point**

$$
\alpha_c = \frac{1}{f - 1}.
$$

Then:

1. if $\alpha > \alpha_c$, then $\mathbb{P}(|C(o)| = \infty) > 0$ (an infinite gel component occurs with positive probability);
2. if $\alpha \le \alpha_c$, then $\mathbb{P}(|C(o)| = \infty) = 0$ (the molecule containing $o$ is finite almost surely, including at criticality $\alpha = \alpha_c$).

## Depends on

- [Flory–Stockmayer branching tree model of gelation](flory-stockmayer-branching-tree-model.md)

## Proof depends on

- [Galton–Watson law for percolation on a regular tree](regular-tree-percolation-galton-watson-lemma.md)
- [Galton–Watson extinction criterion](../../../../Probability/branching-processes/galton-watson-process/extinction-prob-eq-one-iff.md)

## Sources

- A. Yadin, *Percolation* (lecture notes, Ben-Gurion University of the Negev, <https://www.math.bgu.ac.il/~yadina/teaching/percolation/percolation.pdf>): Section 5.4 "Percolation on Regular Trees", Theorem 5.8 ($p_c(T_d) = 1 / (d - 1)$ and $\Theta_{T_d}(p_c) = 0$ for $d \ge 3$).
- D. Das and A. A. Deniz, "Topological Considerations in Biomolecular Condensation", *Biomolecules* 13(1) (2023), 151, <https://doi.org/10.3390/biom13010151> (PMC9855981): Section "2.2. Percolation Approach: Gelation and Phase Separation", Eqs. (1), (2a)–(2c), and (3) ($\alpha_c = p_c = 1 / (f - 1)$, $P_{\mathrm{gel}} = 0$ for $p \le p_c$, and $P_{\mathrm{gel}} > 0$ for $p > p_c$).
- C. Wen, R. Odle and S. Cheng, "Molecular Weight Distribution of Branched Polymers: Comparison between Monte Carlo Simulation and Flory-Stockmayer Theory", *Polymers* 15(7) (2023), 1791, <https://doi.org/10.3390/polym15071791> (PMC10097263): Section "4.2. Fully Reacted Stoichiometric Systems" (Flory gel point $\alpha_c = 1 / (g_2 - 1) = 1/2$ for trifunctional branching agent $g_2 = 3$).
