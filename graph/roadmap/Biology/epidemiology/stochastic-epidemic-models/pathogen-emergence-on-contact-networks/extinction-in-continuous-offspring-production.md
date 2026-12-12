# Extinction in continuous offspring production

This page is about whether an infection that starts from one infected individual dies out in the continuous offspring-production model of an early epidemic. That model is a multi-type branching process with constant infection and recovery rates. The page characterizes the extinction probabilities and works out the single-type case and the probability of emergence.

Consider a multi-type branching process with types $i = 1, \dots, n$. An individual of type $i$ stays infectious for an $\mathrm{Exp}(\gamma)$ time, where $\gamma > 0$ is the recovery rate. During that time it produces type-$j$ infections at constant rate $r_{ij} \ge 0$. Write $R_{ij} = r_{ij}/\gamma$ (the mean number of type-$j$ offspring). The probability generating function of the offspring vector of a type-$i$ individual is $F_i(\mathbf s) = 1/\bigl(1 + \sum_j R_{ij}(1 - s_j)\bigr)$ for $\mathbf s = (s_1, \dots, s_n) \in [0,1]^n$ ([Offspring PGF of continuous offspring production](offspring-pgf-of-continuous-offspring-production.md)). Write $\mathbf F = (F_1, \dots, F_n)$. Let $x_i$ be the probability that the process started from one individual of type $i$ eventually goes extinct, that is, eventually has no infected individuals, and write $\mathbf x = (x_1, \dots, x_n)$. A solution in $[0,1]^n$ is least when it lies componentwise below every other solution in $[0,1]^n$. In the single-type case $n = 1$, write $r = r_{11}$ for the infection rate and $x = x_1$. Then $F_1(s) = 1/(1 + R_0(1 - s))$ with $R_0 = r/\gamma$. Emergence means non-extinction, and its probability is $P_{\mathrm{emerge}} = 1 - x$.

**Theorem.** The extinction probabilities starting from one individual of each type form the least solution $\mathbf x \in [0,1]^n$ of $\mathbf x = \mathbf F(\mathbf x)$. In the single-type case with $r > 0$, with $R_0 = r/\gamma$, $x = 1/(1 + R_0(1 - x))$ is equivalent to $(R_0x - 1)(x - 1) = 0$ for $x \in [0,1]$. So the extinction probability is $\min(1, 1/R_0)$, and the probability of emergence (non-extinction) is $P_{\mathrm{emerge}} = \max\bigl(0,\ 1 - \frac{1}{R_0}\bigr)$.

## Depends on

- [Generation sizes of the branching process](../branching-process-approximation-of-early-epidemi/bp-size.md)
- [Offspring PGF of continuous offspring production](offspring-pgf-of-continuous-offspring-production.md)

## Proof depends on

- [Generation sizes of the branching process](../branching-process-approximation-of-early-epidemi/bp-size.md)
- [Offspring PGF of continuous offspring production](offspring-pgf-of-continuous-offspring-production.md)

## Sources

- G. E. Leventhal, A. L. Hill, M. A. Nowak, S. Bonhoeffer, "Evolution and emergence of infectious diseases in theoretical and real-world networks", Nature Communications 6 (2015) 6101, Methods, section "Branching process calculations for disease emergence in networks" (ultimate extinction probability as the solution of $x_i = F_i(\mathbf x)$; the homogeneous, well-mixed case $P_{\mathrm{emerge}} = 1 - 1/R_0$), <https://doi.org/10.1038/ncomms7101> (PMC4335509).
