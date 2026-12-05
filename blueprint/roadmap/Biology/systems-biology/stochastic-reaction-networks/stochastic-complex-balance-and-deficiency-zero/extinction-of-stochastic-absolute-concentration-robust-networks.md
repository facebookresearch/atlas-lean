# Extinction of stochastic absolute-concentration-robust networks

**Absolute concentration robustness (ACR).** A deterministic mass-action system has ACR in species $X_i$ if $X_i$ takes the same value at every positive equilibrium. **Shinar–Feinberg theorem:** if a mass-action system admits a positive equilibrium, its network has deficiency $\delta = 1$, and two non-terminal complexes differ only in $X_i$, then the system has ACR in $X_i$.

**Example.** For $A + B \xrightarrow{\alpha} 2B$, $B \xrightarrow{\beta} A$ with total $M = c_A + c_B$, every positive equilibrium has $\bar c_A = \beta/\alpha$ (ACR), and it is stable. In the stochastic model, however, the state $(X_A, X_B) = (M, 0)$ is absorbing and is reached with probability one.

**Corollary (extinction of ACR networks; Anderson–Enciso–Johnston).** Let a conservative network satisfy the hypotheses of the Shinar–Feinberg theorem: deficiency one, a positive equilibrium of its deterministic mass-action model for some rate constants, and two non-terminal complexes $y_1, y_2$ that differ only in $X_i$, say $y_1 - y_2 = k e_i$ with $k > 0$. Then, for every choice of stoichiometrically admissible kinetics, the stochastic model undergoes an **extinction event**: with probability one the chain is absorbed in a set of states at which every non-terminal complex is turned off, so the reactions that sustain robustness can no longer fire. These states need not lie on the boundary of the orthant: for $3A + B \to 2A + 2B$, $2A + B \to 3A$ (deficiency one, $A + B$ conserved, positive equilibrium $c_A = k_2/k_1$, non-terminal complexes $3A + B$ and $2A + B$ differing only in $A$), the state $(X_A, X_B) = (1, M-1)$ with $M \ge 2$ is absorbing under mass action and has both counts positive. (The source's abstract describes the absorbing set as states that "reside on the boundary of the state space"; its Theorem 2, which the corollary uses, asserts only that every non-terminal complex is turned off at each positive recurrent state.)

**Timescales.** When absorption is slow relative to the observation window, the relevant object is the quasi-stationary distribution; for the activation/deactivation example the quasi-stationary distribution of $X_A$ converges to a Poisson distribution as $M \to \infty$, recovering the robust deterministic value in the large-copy limit.

## Expansion

Statement prerequisites:

- [Stochastic networks with absolute concentration robustness extinguish non-terminal complexes](../stochastic-acr-networks-extinguish-non-terminal-complexes.md)

## Proof sketch

Since $y_2 \le y_1$ componentwise, $y_1$ is dominated by $y_2$ in the source's sense (written $y_1 \ll y_2$ there, meaning $y_{2,j} \le y_{1,j}$ for every species $j$), so the cited theorem (Theorem 2 of Anderson, Enciso and Johnston) applies: every non-terminal complex is turned off at every positive recurrent state. The network is conservative, so the chain lives on a finite set and is eventually absorbed in a closed communication class, all of whose states are positive recurrent. In that class no non-terminal complex can react. Deterministic ACR and stochastic extinction are therefore two faces of the same structural condition, separated by the large-number limit.

## Sources

- David F. Anderson, Germán A. Enciso and Matthew D. Johnston, "Stochastic analysis of biochemical reaction networks with absolute concentration robustness", *Journal of The Royal Society Interface* 11 (2014), 20130943, <https://doi.org/10.1098/rsif.2013.0943>. Preprint version: arXiv:1310.3761 (2013), Section 2 (activation/deactivation example), Theorems 1–2 (Section 3) and Section 4 (absorption times and quasi-stationary distributions), <https://doi.org/10.48550/arXiv.1310.3761>.
