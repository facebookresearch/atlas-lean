# Extinction of stochastic absolute-concentration-robust networks

**Corollary (extinction of ACR networks; Anderson–Enciso–Johnston).** Let a conservative network satisfy the hypotheses of the Shinar–Feinberg theorem: deficiency one, a positive equilibrium of its deterministic mass-action model for some rate constants, and two non-terminal complexes $y_1, y_2$ that differ only in $X_i$, say $y_1 - y_2 = k e_i$ with $k > 0$. Then, for every choice of stoichiometrically admissible kinetics, the stochastic model undergoes an **extinction event**: from every state $x$ the chain can reach, by reactions that can fire, a state $x'$ such that every non-terminal complex is turned off at every state reachable from $x'$.

## Context

**Absolute concentration robustness (ACR).** A deterministic mass-action system has ACR in species $X_i$ if $X_i$ takes the same value at every positive equilibrium.

When absorption is slow relative to the observation window, the quasi-stationary behavior is the subject of [Poisson limit of absolute-concentration-robust species](poisson-limit-of-absolute-concentration-robust-species.md).

## Informally uses

- [Stochastic networks with absolute concentration robustness extinguish non-terminal complexes](../stochastic-acr-networks-extinguish-non-terminal-complexes.md)

## Proof sketch

Since $y_2 \le y_1$ componentwise, $y_1$ is dominated by $y_2$ in the source's sense (written $y_1 \ll y_2$ there, meaning $y_{2,j} \le y_{1,j}$ for every species $j$), so the cited theorem (Theorem 3.2 of Anderson, Enciso and Johnston) applies: every non-terminal complex is turned off at every positive recurrent state. The network is conservative, so the chain lives on a finite set and is eventually absorbed in a closed communication class, all of whose states are positive recurrent. In that class no non-terminal complex can react.

## Remarks

The source's claims beyond the statement above. Theorem 3.1 (Section 3), due to Shinar and Feinberg (the [Shinar–Feinberg theorem](../../../chemical-reaction-network-theory/absolute-concentration-robustness-shinar-feinberg.md)): "Consider a deterministic mass-action system that admits a positive steady state and suppose that the deficiency of the underlying reaction network is one. If, in the network, there are two non-terminal complexes that differ only in species S, then the system has ACR in S." After Theorem 3.2 (Section 3.1): "Hence, a trajectory of the stochastically modelled system will, with a probability of one, be absorbed by a set of states for which all of the non-terminal complexes are turned off. In particular, the propensity of reactions out of the complexes y1 and y2 will be zero."

## Sources

- David F. Anderson, Germán A. Enciso and Matthew D. Johnston, "Stochastic analysis of biochemical reaction networks with absolute concentration robustness", *Journal of The Royal Society Interface* 11 (2014), 20130943, <https://doi.org/10.1098/rsif.2013.0943>, Section 3.1, Theorem 3.2 and the absorption statement after it (Theorem 2 in arXiv:1310.3761v2, <https://doi.org/10.48550/arXiv.1310.3761>).
