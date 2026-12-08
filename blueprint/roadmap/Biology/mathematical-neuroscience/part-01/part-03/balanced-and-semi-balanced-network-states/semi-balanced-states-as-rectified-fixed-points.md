# Semi-balanced states as rectified fixed points

This page asks how to recognise a semi-balanced rate vector by one equation in the rates, the connectivity and the input. In such a vector, some populations get excess inhibition and are silenced, but no population gets excess excitation.

**Setting.** As in the mean-field rate model $\tau\dot r = -r + f(\overline{JK}[Wr + X])$ for $n$ populations, $r \in \mathbb R^n$ is the vector of population firing rates, $\tau > 0$ is a time constant and $f$ is a non-decreasing f-I curve. The effective connectivity $W$ ($n \times n$) has entries $w_{ab} = J_{ab}K_{ab}/\overline{JK}$. Here $K_{ab}$ is the mean number of connections from population $b$ to population $a$, $J_{ab}$ is their average strength, and $\overline{JK} = \operatorname{mean}(|J_{ab}|K_{ab})$ is the coupling strength. $X \in \mathbb R^n$ is the external input. Write $[\cdot]_+$ for the entrywise positive part, $[x]_+ = \max(0, x)$.

**Definition (semi-balanced state).** A rate vector $r \in \mathbb R^n$ is semi-balanced if for every population $a$:

1. $[Wr + X]_a \le 0$ (no excess excitation);
2. if $[Wr + X]_a < 0$ then $r_a = 0$ (populations with excess inhibition are silenced);
3. $r_a \ge 0$.

Equivalently, populations with positive rates form a balanced sub-network ($[Wr+X]_a = 0$ whenever $r_a > 0$). This is a linear complementarity condition $r \ge 0$, $-(Wr + X) \ge 0$, $r^\top(Wr + X) = 0$, where $r^\top$ is the transpose of $r$.

**Theorem.** *Theorem 1 (fixed-point form).* $r$ is semi-balanced if and only if

$$[\,Wr + X + r\,]_+ = r .$$

## Depends on

- [Breakdown of the classical balanced state](breakdown-of-the-classical-balanced-state.md)

## Proof depends on

None.

## Expansion

If $r_a > 0$ the positive part is active, so $r_a = [Wr+X]_a + r_a$ and $[Wr+X]_a = 0$. If $r_a = 0$ then $[Wr+X]_a^+ = 0$, i.e. $[Wr+X]_a \le 0$. The converse checks the two cases directly. When this linear complementarity problem has a unique solution for every $X$ (for example when $-W$ is a P-matrix), $r$ is a continuous piecewise linear function of $X$. Its linear piece changes as different populations are silenced, like the hidden layer of a ReLU network. This gives semi-balanced spiking networks nonlinear stimulus representations, which in simulation improve linear decoding of hand-written digits.

## Sources

- C. Baker, V. Zhu, R. Rosenbaum, "Nonlinear stimulus representations in neural circuits with approximate excitatory-inhibitory balance", PLoS Computational Biology 16 (2020) e1008192, Results (semi-balanced state, Eq. 4) and Methods, Theorem 2 (Derivation and analysis of firing rates in the semi-balanced state), <https://doi.org/10.1371/journal.pcbi.1008192> (PMC7526938).
