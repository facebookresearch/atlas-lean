# Waiting-time contribution to the irreversibility of semi-Markov processes

For a stationary finite-state semi-Markov jump process, the trajectory relative entropy rate against time reversal decomposes into a state-affinity term determined by the embedded jump chain and a non-negative waiting-time divergence term that vanishes for Poisson jumps on time-reversal-invariant states but can detect irreversibility even when all stationary currents vanish.

**Setting.** Work in a [finite-state semi-Markov jump process](finite-state-semi-markov-jump-process.md) on $\{1, \dots, N\}$ ($N \ge 2$) with irreducible embedded jump matrix $(p_{\beta\alpha})$, unique stationary visit distribution $R$, mean step duration $T > 0$, stationary currents $J_{\beta\alpha}^{\mathrm{ss}}$, and time-reversal involution $\alpha \mapsto \tilde\alpha$ satisfying $p_{\beta\alpha} > 0 \iff p_{\tilde\alpha\tilde\beta} > 0$. Assume the conditional waiting-time divergence

$$
D\big[\psi(\cdot \mid \beta \to \mu) \,\big\|\, \psi(\cdot \mid \tilde\beta \to \tilde\alpha)\big] < \infty
$$

holds for every allowed two-step sequence ($p_{\beta\alpha} > 0$ and $p_{\mu\beta} > 0$). Sums below range over allowed transitions ($p_{\beta\alpha} > 0$, respectively $p_{\mu\beta} p_{\beta\alpha} > 0$).

**Theorem.**

1. *General decomposition.* In the stationary regime (averaging over stationary initial jumps with weight $p_{\alpha_1, \alpha_0} R_{\alpha_0}$), the limit defining $\delta S_{\mathrm{KLD}}$ exists and $\dot S_{\mathrm{KLD}}=\dot S_{\mathrm{aff}}+\dot S_{\mathrm{WTD}}$, where

    $$
    \dot S_{\mathrm{aff}} = \frac{1}{T} \sum_{\alpha, \beta} p_{\beta\alpha} R_\alpha \ln\frac{p_{\beta\alpha}}{p_{\tilde\alpha\tilde\beta}},
    $$

    $$
    \dot S_{\mathrm{WTD}} = \frac{1}{T} \sum_{\alpha, \beta, \mu} p_{\mu\beta} p_{\beta\alpha} R_\alpha D\big[\psi(\cdot \mid \beta \to \mu) \,\big\|\, \psi(\cdot \mid \tilde\beta \to \tilde\alpha)\big] \ge 0.
    $$

2. *Even states and zero-current vanishing of affinity.* If every state is invariant under time reversal ($\tilde\alpha = \alpha$), then

    $$
    \dot S_{\mathrm{aff}} = \frac{1}{T} \sum_{\alpha < \beta} J_{\beta\alpha}^{\mathrm{ss}} \ln\frac{p_{\beta\alpha}}{p_{\alpha\beta}},
    $$

    so $\dot S_{\mathrm{aff}} = 0$ whenever all stationary currents vanish ($J_{\beta\alpha}^{\mathrm{ss}} = 0$ for all $\alpha, \beta$).

3. *Markovian / Poisson-jump limit.* If $\tilde\alpha = \alpha$ and the conditional waiting-time density at each state $\beta$ does not depend on the target state ($\psi(\cdot \mid \beta \to \mu) = \psi_\beta$ for all allowed $\mu$, as in continuous-time Markov processes with exponential waiting times), then $\dot S_{\mathrm{WTD}} = 0$ and $\dot S_{\mathrm{KLD}} = \dot S_{\mathrm{aff}}$.

## Depends on

- [Finite-state semi-Markov jump process and trajectory relative entropy](finite-state-semi-markov-jump-process.md)

## Proof depends on

- [Single-jump log-likelihood splitting for semi-Markov densities](single-jump-log-likelihood-splitting-lemma.md)

## Remarks

In Eq. (1) of the source, the physical entropy production bound is $\dot S \ge \dot S_{\mathrm{KLD}}$ where the source's per-time trajectory divergence $\dot S_{\mathrm{KLD}}$ includes Boltzmann's constant $k_B$; here, as in Eqs. (2)–(4) and (43)–(47) of the source, $k_B = 1$ and $\dot S_{\mathrm{KLD}}$ denotes $\delta S_{\mathrm{KLD}} / T$.

## Proof sketch

Expand the trajectory log-likelihood ratio as

$$
\ln\frac{P(\gamma)}{P(\tilde\gamma)} = \sum_{k=1}^n \ln\frac{\psi_{\alpha_{k+1}, \alpha_k}(t_k)}{\psi_{\tilde\alpha_{k-1}, \tilde\alpha_k}(t_k)}
$$

and apply [single-jump log-likelihood splitting for semi-Markov densities](single-jump-log-likelihood-splitting-lemma.md) to each $t_k$ integral after integrating out the remaining waiting times. Under stationary initialization $(\alpha_0, \alpha_1) \sim p_{\alpha_1, \alpha_0} R_{\alpha_0}$, every step $k \in \{1, \dots, n\}$ has pair probability $p_{\beta\alpha} R_\alpha$ for $(\alpha_{k-1}, \alpha_k) = (\alpha, \beta)$, so each triplet $(\alpha_{k-1}, \alpha_k, \alpha_{k+1}) = (\alpha, \beta, \mu)$ contributes

$$
p_{\mu\beta}\ln\frac{p_{\mu\beta}}{p_{\tilde\alpha\tilde\beta}} + p_{\mu\beta}\,D\big[\psi(\cdot \mid \beta \to \mu) \,\big\|\, \psi(\cdot \mid \tilde\beta \to \tilde\alpha)\big]
$$

weighted by $p_{\beta\alpha} R_\alpha$. Summing the probability log-ratio over $\mu$ and $\alpha$ using $\sum_\alpha p_{\beta\alpha} R_\alpha = R_\beta$ and $\sum_\mu p_{\mu\beta} = 1$ yields

$$
\sum_{\alpha, \beta, \mu} p_{\mu\beta} p_{\beta\alpha} R_\alpha \ln\frac{p_{\mu\beta}}{p_{\tilde\alpha\tilde\beta}} = \sum_{\alpha, \beta} p_{\beta\alpha} R_\alpha \ln\frac{p_{\beta\alpha}}{p_{\tilde\alpha\tilde\beta}},
$$

and dividing by $T$ gives part 1. Grouping $(\alpha, \beta)$ with $(\beta, \alpha)$ when $\tilde\alpha = \alpha$ gives part 2, and $D[\psi_\beta \,\|\, \psi_\beta] = 0$ gives part 3.

## Sources

- I. A. Martínez, G. Bisker, J. M. Horowitz and J. M. R. Parrondo, "Inferring broken detailed balance in the absence of observable currents", *Nature Communications* 10(1) (2019), 3542, <https://doi.org/10.1038/s41467-019-11051-w> (open-access text in PMC6684597): Eq. (1); section "Irreversibility in semi-Markov processes" (Eqs. (2)–(4), even-state forms); and Methods section "Irreversibility in semi-Markov processes" (Eqs. (41)–(46) for general $\tilde\alpha$ and Eq. (47) for $\tilde\alpha = \alpha$).
