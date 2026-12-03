# Waiting-time contribution to the irreversibility of semi-Markov processes

For a stationary semi-Markov jump process, the Kullback–Leibler divergence rate between its trajectories and their time reverses is the sum of an affinity term, from the jump sequence alone, and a waiting-time term, from the divergence between the waiting-time distributions of a jump and of its reversed counterpart; the second term can reveal irreversibility in a trajectory with no net current.

**Setting.** Let $\alpha(t)$ be a semi-Markov process: a renewal process on the states $\alpha = 1, \dots, N$ whose waiting times in a given state are positive, independent and identically distributed. After arriving at $\alpha$ at time $0$, it jumps to $\beta \ne \alpha$ in $[t, t + dt]$ with probability $\psi_{\beta\alpha}(t)\, dt$, where $p_{\beta\alpha} = \int_0^\infty \psi_{\beta\alpha}(t)\, dt$ form a stochastic matrix ($\psi_{\alpha\alpha} = 0$, $\sum_\beta p_{\beta\alpha} = 1$), and $\psi(t \mid \alpha \to \beta) = \psi_{\beta\alpha}(t)/p_{\beta\alpha}$ is the waiting-time density conditioned on the jump. At every visit to a given state $\alpha$, independently of the past, the waiting time and the next state have this same joint law; the law depends on $\alpha$ and need not be the same for different states. Let $R$ be the normalized right eigenvector of $(p_{\beta\alpha})$ with eigenvalue $1$, which the source identifies with the fraction of visits to each state. Let $\tau_\alpha$ be the mean waiting time in $\alpha$, $T = \sum_\alpha \tau_\alpha R_\alpha$ the mean duration of a step, $J^{ss}_{\beta\alpha} = p_{\beta\alpha}R_\alpha - p_{\alpha\beta}R_\beta$ the net probability flow per step from $\alpha$ to $\beta$, and $D[\,\cdot\,\|\,\cdot\,]$ the Kullback–Leibler divergence of densities on $(0, \infty)$.

This page takes the number of states $N$ finite, every state invariant under time reversal (the case $\tilde\alpha = \alpha$ of the source, which allows states to change under time reversal and states its Eqs. (3)–(4) for this case), the embedded jump chain irreducible (so that $R$ is unique), every $\tau_\alpha$ finite, $p_{\beta\alpha} > 0$ exactly when $p_{\alpha\beta} > 0$, and the divergences in $\dot S_{\mathrm{WTD}}$ finite, and states the result only under these assumptions. The sums below range only over allowed transitions: $p_{\beta\alpha}>0$ in the affinity term and $p_{\mu\beta}p_{\beta\alpha}>0$ in the waiting-time term.

A trajectory $\gamma$ with $n$ jumps is the sequence of jumps and waiting times $\alpha_1 \xrightarrow{t_1} \alpha_2 \xrightarrow{t_2} \cdots \xrightarrow{t_n} \alpha_{n+1}$; let $\alpha_0$ be the state occupied before the jump into $\alpha_1$, which occurs at time $0$. Conditioned on this initial jump $\alpha_0 \to \alpha_1$, the trajectory has the probability density $P(\gamma) = \psi_{\alpha_2\alpha_1}(t_1)\,\psi_{\alpha_3\alpha_2}(t_2) \cdots \psi_{\alpha_{n+1}\alpha_n}(t_n)$ in the waiting times. Its time reverse $\tilde\gamma$ is $\alpha_n \xrightarrow{t_n} \alpha_{n-1} \xrightarrow{t_{n-1}} \cdots \xrightarrow{t_1} \alpha_0$; conditioned on its initial jump $\alpha_{n+1} \to \alpha_n$ at time $0$, it has the density $P(\tilde\gamma) = \psi_{\alpha_0\alpha_1}(t_1)\,\psi_{\alpha_1\alpha_2}(t_2) \cdots \psi_{\alpha_{n-1}\alpha_n}(t_n)$. The source notes that the initial jumps of $\gamma$ and $\tilde\gamma$ do not contribute to the entropy production in the stationary regime. For forward trajectories with the stated initial-jump conditioning, the source defines the relative entropy per jump by the forward log-likelihood expectation

$$\delta S_{\mathrm{KLD}} = \lim_{n \to \infty} \frac1n\,\mathbb{E}_{P(\gamma)}\!\left[\ln\frac{P(\gamma)}{P(\tilde\gamma)}\right],$$

where the expectation sums over the allowed state sequences and integrates the waiting times against the forward density $P(\gamma)$. The divergence rate per unit time is $\dot S_{\mathrm{KLD}} = \delta S_{\mathrm{KLD}} / T$.

**Statement.** The limit defining $\delta S_{\mathrm{KLD}}$ exists, and $\dot S_{\mathrm{KLD}} = \dot S_{\mathrm{aff}} + \dot S_{\mathrm{WTD}}$, where

$$\dot S_{\mathrm{aff}} = \frac1T \sum_{\alpha, \beta} p_{\beta\alpha} R_\alpha \ln\frac{p_{\beta\alpha}}{p_{\alpha\beta}} = \frac1T \sum_{\alpha < \beta} J^{ss}_{\beta\alpha} \ln\frac{p_{\beta\alpha}}{p_{\alpha\beta}},$$

$$\dot S_{\mathrm{WTD}} = \frac1T \sum_{\alpha, \beta, \mu} p_{\mu\beta}\, p_{\beta\alpha}\, R_\alpha\, D\bigl[\psi(t \mid \beta \to \mu)\, \big\|\, \psi(t \mid \beta \to \alpha)\bigr].$$

In particular $\dot S_{\mathrm{aff}} = 0$ in the absence of currents, $J^{ss} = 0$. For Poisson jumps, where all waiting-time distributions of jumps starting at a given state are equal, every $D[\psi(t \mid \beta \to \mu)\,\|\,\psi(t \mid \beta \to \alpha)]$ vanishes, so $\dot S_{\mathrm{WTD}} = 0$.

## Context

Hidden internal states of a molecular motor make its observed stepping non-Markovian; when the steps are decimated to a semi-Markov process, the source uses this decomposition, with the bound $\dot S \ge \dot S_{\mathrm{KLD}}$ of its Eq. (1) (in which the source's $\dot S_{\mathrm{KLD}}$ includes the factor $k_B$; on this page, as in the source's Eqs. (3)–(4), $k_B = 1$), to detect irreversibility in stationary trajectories with zero current, where $\dot S_{\mathrm{WTD}}$ can be positive, from waiting-time statistics alone.

## Depends on

None.

## Proof depends on

None.

## Expansion

The source obtains the decomposition by expanding the forward log-likelihood expectation for the conditional trajectory densities (Methods, Eqs. (33)–(43)) and dividing its per-jump limit by $T$ (Eq. (44)), with the time-reversed trajectory defined as in its Fig. 5 and Methods. An expansion supplies the forward path law, the existence of that limit, and the chain-rule computation; relating $\delta S_{\mathrm{KLD}} / T$ to the per-time limit $\lim_{t \to \infty} \frac1t D[P(\gamma_t) \,\|\, P(\tilde\gamma_t)]$ of the source's Eq. (1) is the step for which the regenerative-cycle lead below is intended. The second-order semi-Markov version for decimated networks (its Eq. (5) and the following) is a separate statement.

Proof leads: the relative-entropy chain rule for finite measures and Markov kernels is the pinned Mathlib theorem `InformationTheory.klDiv_compProd_eq_add` (in `Mathlib/InformationTheory/KullbackLeibler/ChainRule.lean`); the [renewal-reward theorem](../../../../Probability/point-processes/renewal-processes/renewal-reward-theorem.md) and the [elementary renewal theorem](../../../../Probability/point-processes/renewal-processes/elementary-renewal-theorem.md) can be applied after constructing regenerative cycles at returns to a fixed state of the embedded chain; individual jumps are not independent renewal cycles.

## Sources

- I. A. Martínez, G. Bisker, J. M. Horowitz and J. M. R. Parrondo, "Inferring broken detailed balance in the absence of observable currents", *Nature Communications* 10(1) (2019), 3542, [doi.org](https://doi.org/10.1038/s41467-019-11051-w). Cited from the published article's open-access text in PubMed Central, [pmc.ncbi.nlm.nih.gov](https://pmc.ncbi.nlm.nih.gov/articles/PMC6684597/): Eq. (1); the section "Irreversibility in semi-Markov processes", Eqs. (2)–(4) and the text after Eq. (4); and Methods, "Irreversibility in semi-Markov processes", Eqs. (33)–(47), for the conditioning on the initial jumps, time reversal of states, the per-jump relative entropy and the division by $T$.
