# Germinal-center competitive affinity exclusion

When multiple B-cell clones with distinct antigen-binding affinities compete purely for a single limiting antigen pool under Michaelis–Menten uptake kinetics, every positive trajectory is bounded, no two clones can coexist at equilibrium, and all lower-affinity clones go extinct.

**Theorem.** Consider $n \ge 2$ B-cell clones with positive initial abundances $B_1(0), \dots, B_n(0) > 0$ competing for a single shared antigen pool $A(0) > 0$ supplied at constant rate $S_A > 0$, cleared at rate $d_A > 0$, and consumed proportionally to clonal uptake:

$$\frac{dB_i}{dt} = \Bigl(\frac{\rho_{\max} K_i A}{1 + K_i A} - d_B\Bigr) B_i \qquad (i = 1, \dots, n),$$

$$\frac{dA}{dt} = S_A - d_A A - \sum_{i=1}^n \gamma_i\,\frac{\rho_{\max} K_i A}{1 + K_i A}\,B_i,$$

with common maximal division rate $\rho_{\max} > d_B > 0$, consumption coefficients $\gamma_i > 0$, and strictly ordered binding affinities $K_1 > K_2 > \dots > K_n > 0$. Define the break-even antigen threshold of clone $i$ by

$$A_i^* = \frac{d_B}{K_i\,(\rho_{\max} - d_B)} > 0.$$

**1. (Ordered break-even thresholds and no coexistence.)** $A_1^* < A_2^* < \dots < A_n^*$, and no equilibrium can have $B_i^* > 0$ and $B_j^* > 0$ for distinct indices $i \ne j$.

**2. (Unconditional exclusion of lower-affinity clones.)** Every positive solution remains bounded on $[0, \infty)$ with $\liminf_{t \to \infty} A(t) > 0$, and all lower-affinity clones go extinct: $\lim_{t \to \infty} B_i(t) = 0$ for every $i = 2, \dots, n$.

**3. (Clone-1 boundary equilibrium.)** A positive single-clone equilibrium where only clone $1$ survives exists if and only if $A_1^* < S_A / d_A$, in which case it is unique with $A^* = A_1^*$ and $B_1^* = (S_A - d_A A_1^*) / (\gamma_1 d_B) > 0$.

## Sources

- S. B. Hsu, S. Hubbell, and P. Waltman, "A mathematical theory for single-nutrient competition in continuous cultures of micro-organisms", *SIAM Journal on Applied Mathematics* 32(2) (1977), 366–383 (competitive exclusion for Monod/Michaelis–Menten uptake of a single shared resource), <https://doi.org/10.1137/0132030>.
- H. L. Smith and P. Waltman, *The Theory of the Chemostat: Dynamics of Microbial Competition*, Cambridge University Press (1995), Chapter 2, <https://doi.org/10.1017/CBO9780511530043>.
- T. B. Kepler and A. S. Perelson, "Somatic hypermutation in B cells: an optimal control treatment", *Journal of Theoretical Biology* 164(1) (1993), 37–64 (germinal-center B-cell affinity competition formulation), <https://doi.org/10.1006/jtbi.1993.1139>.
