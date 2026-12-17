# Volatility uncertainty and stability under pasting

Fix $T > 0$ and let $\Omega = \{\omega \in C([0, T]; \mathbb R^d) : \omega_0 = 0\}$ with the uniform topology, canonical process $B$, Wiener measure $P_0$ and raw filtration $\mathbb F^\circ = (\mathcal F^\circ_t)$, $\mathcal F^\circ_t = \sigma(B_s, s \le t)$.

- $\mathcal P_S$ is the set of laws $P^\alpha = P_0 \circ (X^\alpha)^{-1}$ of the Itô integrals $X^\alpha_t = \int_0^t \alpha_s^{1/2}\,dB_s$ under $P_0$, where $\alpha$ ranges over $\mathbb F^\circ$-progressively measurable processes with values in the strictly positive definite $d \times d$ matrices and $\int_0^T |\alpha_t|\,dt < \infty$ $P_0$-almost surely. A nonempty set $\mathcal P \subseteq \mathcal P_S$ models the possible volatility scenarios.
- A set is *$\mathcal P$-polar* if it is a $P$-null set for every $P \in \mathcal P$, and a property holds *$\mathcal P$-quasi surely* if it holds outside a $\mathcal P$-polar set. $L^1_{\mathcal P}(\mathcal F^\circ_t)$ is the space of $\mathcal F^\circ_t$-measurable $X$ with $\sup_{P \in \mathcal P} E_P|X| < \infty$, modulo quasi-sure equality, and $L^1_{\mathcal P} = L^1_{\mathcal P}(\mathcal F^\circ_T)$.
- For $A \subseteq \mathcal F^\circ_T$ and $P \in \mathcal P$, $\mathcal P(A, P) = \{P' \in \mathcal P : P' = P \text{ on } A\}$.
- $\mathcal P$ is *stable under pasting* if for all $P \in \mathcal P$, every $\mathbb F^\circ$-stopping time $\tau$ with finitely many values, $\Lambda \in \mathcal F^\circ_\tau$ and $P_1, P_2 \in \mathcal P(\mathcal F^\circ_\tau, P)$, the measure

    $$\bar P(A) = E_P\big[P_1(A \mid \mathcal F^\circ_\tau)1_\Lambda + P_2(A \mid \mathcal F^\circ_\tau)1_{\Lambda^c}\big]$$

    again belongs to $\mathcal P$.

- For a set $\mathcal H \subseteq L^1_{\mathcal P}$ of claims, $\mathcal P$ is *time-consistent on $\mathcal H$* if for all $P \in \mathcal P$, $X \in \mathcal H$ and stopping times $\sigma \le \tau$ with finitely many values,

    $$\operatorname*{ess\,sup}^P_{P' \in \mathcal P(\mathcal F^\circ_\sigma, P)} E_{P'}\Big[\operatorname*{ess\,sup}^{P'}_{P'' \in \mathcal P(\mathcal F^\circ_\tau, P')} E_{P''}[X \mid \mathcal F^\circ_\tau] \,\Big|\, \mathcal F^\circ_\sigma\Big] = \operatorname*{ess\,sup}^P_{P' \in \mathcal P(\mathcal F^\circ_\sigma, P)} E_{P'}[X \mid \mathcal F^\circ_\sigma]$$

    $P$-almost surely, where $\operatorname{ess\,sup}^P$ is the essential supremum under $P$.

- $\mathbb F = (\mathcal F_t)$ with $\mathcal F_t = \mathcal F^\circ_{t+} \vee \mathcal N^{\mathcal P}$, where $\mathcal N^{\mathcal P}$ is the collection of $\mathcal P$-polar sets in $\mathcal F^\circ_T$.
- The *standing assumption* on $\mathcal P$ and $\mathcal H$ is that $\mathcal P$ is stable under pasting and that for every $X \in \mathcal H$ and $t \in [0, T]$ there is an $\mathcal F^\circ_t$-measurable $\mathcal E^\circ_t(X)$ with

    $$\mathcal E^\circ_t(X) = \operatorname*{ess\,sup}^P_{P' \in \mathcal P(\mathcal F^\circ_t, P)} E_{P'}[X \mid \mathcal F^\circ_t] \quad P\text{-almost surely for every } P \in \mathcal P.$$

## Sources

- M. Nutz and H. M. Soner, "Superhedging and dynamic risk measures under volatility uncertainty", *SIAM Journal on Control and Optimization* 50(4):2065–2089, 2012, <https://doi.org/10.1137/100814925>, read from arXiv:1011.2958v2, whose arXiv comment states that it is forthcoming in the journal: Section 2, (2.1) and the definitions of polar sets and $L^1_{\mathcal P}$; Section 3, Definitions 3.1 and 3.2; Section 4, Assumption 4.1 and the definition of $\mathbb F$.
