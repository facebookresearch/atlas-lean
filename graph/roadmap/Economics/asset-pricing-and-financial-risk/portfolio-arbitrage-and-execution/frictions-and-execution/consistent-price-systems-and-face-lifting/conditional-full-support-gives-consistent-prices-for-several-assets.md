# Conditional full support gives consistent price systems for several risky assets

Let $T > 0$ and let $(S_t)_{t \in [0, T]}$ be a continuous adapted $\mathbb R^d_{++}$-valued process with [conditional full support](conditional-full-support.md), on a filtered probability space satisfying the standing assumptions there. Then for every $\varepsilon > 0$, $S$ admits an $\varepsilon$-consistent price system.

## Depends on

- [Conditional full support and consistent price systems](conditional-full-support.md)

## Proof depends on

- [Conditional Esscher transform with small second moment](conditional-esscher-transform.md)
- [Conditional supports of the bid–ask exits under conditional full support](conditional-supports-of-bid-ask-exits.md)
- [Equivalent conditions for uniform integrability of a martingale](../../../../../Probability/martingales/martingale-convergence-theorems/uniform-integrable-tfae-2.md)
- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Fatou's lemma](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)

## Proof

Fix $\varepsilon > 0$, choose $\varepsilon_0 \in (0, 1)$ with $(1 + \varepsilon_0)^3 \le 1 + \varepsilon$, write $a = 1 + \varepsilon_0$, and define $\tau_n$, $A_n = \{\tau_n = T\}$ and $\Delta_n = (S_{\tau_n} - S_{\tau_{n-1}}) 1_{\Omega \setminus A_n}$ with $\varepsilon_0$ as on the page on [bid–ask exits](conditional-supports-of-bid-ask-exits.md).

1. *Finitely many steps.* As in the one-asset proof, uniform continuity of each $\log S^i$ on $[0, T]$ shows $\tau_n = T$ for all large $n$, so $A_n \uparrow \Omega$. On $\{\tau_n < T\}$ some coordinate has moved by the factor $a^{\pm 1}$ and all ratios $S^i_{\tau_n} / S^i_{\tau_{n-1}}$ lie in $[a^{-1}, a]$.
2. *Densities.* Apply the conditional Esscher lemma with $\mathcal G = \mathcal F_{\tau_{n-1}}$, $\mathcal H = \mathcal F_{\tau_n}$, $A = A_{n-1}$, $X = \Delta_n$ and $\eta = 2^{-n}$; its hypotheses hold by the lemma on bid–ask exits ($\Delta_n = 0$ on $A_{n-1}$). The lemma needs a bounded $X$, while $|\Delta_n| \le \sqrt d\, a \max_i S^i_{\tau_{n-1}}$ is only bounded by an $\mathcal F_{\tau_{n-1}}$-measurable quantity; so apply it on each set

    $$B_k = \{k - 1 \le \max_i S^i_{\tau_{n-1}} < k\} \in \mathcal F_{\tau_{n-1}},$$

    with $A_{n-1} \cup (\Omega \setminus B_k)$ in place of $A$ and $\Delta_n 1_{B_k}$ in place of $X$, and paste the densities as $Z_n = \sum_k 1_{B_k} Z_n^{(k)}$. This gives $Z_n > 0$ with $E[Z_n \mid \mathcal F_{\tau_{n-1}}] = 1$, $E[Z_n \Delta_n \mid \mathcal F_{\tau_{n-1}}] = 0$, $E[Z_n |\Delta_n|^2 \mid \mathcal F_{\tau_{n-1}}] \le 2^{-n}$ and $E[Z_n 1_{\{\Delta_n \ne 0\}} \mid \mathcal F_{\tau_{n-1}}] \le 2^{-n}$, with $Z_n = 1$ on $A_{n-1}$. Let $L_n = \prod_{i \le n} Z_i$, so $E[L_n] = 1$, and $L = \lim_n L_n$, which equals $L_n$ on $A_n$ and is positive.

3. *The measure.* Since $\Omega \setminus A_n \subseteq \{\Delta_n \ne 0\}$,

    $$E[L_n 1_{\Omega \setminus A_n}] = E[L_{n-1} E[Z_n 1_{\Omega \setminus A_n} \mid \mathcal F_{\tau_{n-1}}]] \le 2^{-n}.$$

     By monotone convergence,

    $$E[L] = \lim_n E[L_n 1_{A_n}] = 1 - \lim_n E[L_n 1_{\Omega \setminus A_n}] = 1.$$

    So $Q(B) = E[L 1_B]$ is a probability with the same null sets as $P$. Fatou's lemma gives $E[L 1_B] \le E[L_n 1_B]$ for $B \in \mathcal F_{\tau_n}$ and for its complement, and the two add up to $1 = E[L_n]$, so $L_n$ is the density of $Q$ on $\mathcal F_{\tau_n}$.

4. *A square-integrable martingale.* Let $M_n = S_0 + \sum_{l \le n} \Delta_l$. By step 3 and the second property, $M$ is a $Q$-martingale for $(\mathcal F_{\tau_n})$, and its increments are orthogonal in $L^2(Q)$, so

    $$E_Q |M_n|^2 = |S_0|^2 + \sum_{l \le n} E[L_{l-1} E[Z_l |\Delta_l|^2 \mid \mathcal F_{\tau_{l-1}}]] \le |S_0|^2 + 1.$$

    So $M$ is bounded in $L^2(Q)$, hence uniformly integrable, and the linked equivalence gives $M_\infty$ with $M_n = E_Q[M_\infty \mid \mathcal F_{\tau_n}]$. On $\{\tau_n < T\}$, $M_n = S_{\tau_n}$; on $\{\tau_n = T\}$, $M_n = S_{\tau_m}$ for the last $m$ with $\tau_m < T$, and $S^i_T / S^i_{\tau_m} \in [a^{-1}, a]$ for each $i$.

5. *The price system.* Let $\tilde S_t = E_Q[M_\infty \mid \mathcal F_t]$. With $\nu = \min\{n : \tau_n > t\}$ for $t < T$, the localization argument of the one-asset proof gives $\tilde S_t = E_Q[M_\nu \mid \mathcal F_t]$, and the same ratio bounds, coordinate by coordinate, give $a^{-3} S^i_t \le \tilde S^i_t \le a^3 S^i_t$ almost surely; for $t = T$, $\tilde S_T = M_\infty$ and $M^i_\infty / S^i_T \in [a^{-1}, a]$. So $(\tilde S, Q)$ is an $\varepsilon$-consistent price system.

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Theorem 1.2 and its proof in Section 3.
