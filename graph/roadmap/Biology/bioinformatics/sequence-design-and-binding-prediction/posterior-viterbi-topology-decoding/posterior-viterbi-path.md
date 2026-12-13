# Posterior-Viterbi decoder

For a topology grammar $G$ on the states $0, \dots, n - 1$, a
labelling $\ell$ and label weights $\pi$, the decoded path of length $T + 1$ is the backtracked
Viterbi path of the decoding model of $G$, $\ell$ and $\pi$ (ties are broken towards the first
state).

## Sources

- Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding" (the Viterbi assignment of the second-stage graph).
