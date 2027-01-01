# Tape-cell states in a parameterized process array

**Definition (Esparza, Section 1, p. 2).** Fix a Turing machine with finite tape alphabet $\Gamma$ and finite control-state set $Q$. Its local tape-cell state set is $S(\Gamma,Q) = \{\mathrm{false},\mathrm{true}\} \times \Gamma \times Q$. In a state $(h,a,q)$, the flag $h$ is true exactly when the head is on the cell, $a$ is the symbol stored in the cell, and $q$ records the machine's control state only when the head is on the cell. Two triples $(h,a,q)$ and $(h',a',q')$ in $S(\Gamma,Q)$ encode the same cell information exactly when $h=h'$, $a=a'$, and $h=\mathrm{false}$ or $q=q'$, with the last two alternatives grouped as $(h=\mathrm{false} \lor q=q')$.

## Sources

- Javier Esparza, “Keeping a Crowd Safe: On the Complexity of Parameterized Verification,” *STACS 2014*, LIPIcs 25, pp. 1–10, [doi:10.4230/LIPIcs.STACS.2014.1](https://doi.org/10.4230/LIPIcs.STACS.2014.1), Section 1, p. 2, opening paragraph (the three local variables of the tape-cell simulation and when the control-state variable matters).
