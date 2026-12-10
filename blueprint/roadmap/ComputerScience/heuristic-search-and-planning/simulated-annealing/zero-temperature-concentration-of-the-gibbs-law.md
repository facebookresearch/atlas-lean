# Zero-temperature concentration of the Gibbs law

This page concerns the Gibbs law of a real function on a finite set as its temperature tends to zero. It asks where that law puts its mass in the limit and what limiting law it approaches.

Let $V$ be a real function on a finite nonempty set $S$ and, for $T > 0$, let $\pi_T(x) = \exp(-V(x)/T)/Z_T$ with $Z_T = \sum_{y \in S} \exp(-V(y)/T)$ be the Gibbs law at temperature $T$. Write $\min V = \min_{y \in S} V(y)$ and let $S^* = \{x \in S : V(x) = \min V\}$ be the set of global minimizers of $V$. For $A \subseteq S$, $\pi_T(A) = \sum_{x \in A} \pi_T(x)$. The uniform law on $S^*$ gives mass $1/|S^*|$ to each point of $S^*$ and mass $0$ to every other point of $S$. That $\pi_T$ converges to it means that $\pi_T(x)$ tends to that mass for every $x \in S$.

**Theorem.** As $T \to 0^+$, $\pi_T(S^*) \to 1$, where $S^*$ is the set of global minimizers of $V$, and $\pi_T$ converges to the uniform law on $S^*$: for $x \notin S^*$, $\pi_T(x)/\pi_T(s^*) = \exp(-(V(x) - \min V)/T) \to 0$ for any $s^* \in S^*$.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, American Mathematical Society (author copy), Example 3.2 (Section 3.2.1); take $f = -V$ and $\lambda = e^{1/T}$. <https://pages.uoregon.edu/dlevin/MARKOV/markovmixing.pdf>
