# Waiting-time contribution to the irreversibility of semi-Markov processes

For a stationary semi-Markov jump process, the Kullback–Leibler divergence rate between its trajectories and their time reverses is the sum of an affinity term, from the jump sequence alone, and a waiting-time term, from the divergence between the waiting-time distributions of a jump and of its reversed counterpart; the second term can reveal irreversibility in a trajectory with no net current.

**Setting.** Let $\alpha(t)$ be a semi-Markov process, a renewal process on a finite set of states $\alpha = 1, \dots, N$ whose waiting times in a given state are positive, independent and identically distributed: after arriving at $\alpha$ at time $0$, it jumps to $\beta \ne \alpha$ in $[t, t + dt]$ with probability $\psi_{\beta\alpha}(t)\, dt$, where $p_{\beta\alpha} = \int_0^\infty \psi_{\beta\alpha}(t)\, dt$ form a stochastic matrix ($\psi_{\alpha\alpha} = 0$, $\sum_\beta p_{\beta\alpha} = 1$), and $\psi(t \mid \alpha \to \beta) = \psi_{\beta\alpha}(t)/p_{\beta\alpha}$ is the waiting-time density conditioned on the jump. Let $R$ be the normalized right eigenvector of $(p_{\beta\alpha})$ with eigenvalue $1$; the source notes that, if the embedded jump chain is ergodic, $R_\alpha$ is the fraction of visits to $\alpha$ in the stationary regime, and this page assumes the embedded chain irreducible, so that $R$ is unique. Let $\tau_\alpha$ be the mean waiting time in $\alpha$, $T = \sum_\alpha \tau_\alpha R_\alpha$ the mean duration of a step, $J^{ss}_{\beta\alpha} = p_{\beta\alpha}R_\alpha - p_{\alpha\beta}R_\beta$, and $D[\,\cdot\,\|\,\cdot\,]$ the Kullback–Leibler divergence of densities on $(0, \infty)$. Assumptions of this page, not stated by the source: every $\tau_\alpha$ is finite, $p_{\beta\alpha} > 0$ exactly when $p_{\alpha\beta} > 0$, and the divergences in $\dot S_{\mathrm{WTD}}$ are finite; without them some terms may be $+\infty$, and the page makes no claim in that case.

The sums below range only over allowed transitions: $p_{\beta\alpha}>0$ in the affinity term and
$p_{\mu\beta}p_{\beta\alpha}>0$ in the waiting-time term. Reversibility of the support then makes every conditional
density in those terms defined; terms with zero transition weight are omitted without evaluating a quotient.
The joint law of waiting time and next state is the same at every visit to a given state, not identical across all states.

**Statement.** The divergence rate $\dot S_{\mathrm{KLD}}$ between the stationary forward and time-reversed trajectory measures satisfies $\dot S_{\mathrm{KLD}} = \dot S_{\mathrm{aff}} + \dot S_{\mathrm{WTD}}$, where

$$\dot S_{\mathrm{aff}} = \frac1T \sum_{\alpha, \beta} p_{\beta\alpha} R_\alpha \ln\frac{p_{\beta\alpha}}{p_{\alpha\beta}} = \frac1T \sum_{\alpha < \beta} J^{ss}_{\beta\alpha} \ln\frac{p_{\beta\alpha}}{p_{\alpha\beta}},$$

$$\dot S_{\mathrm{WTD}} = \frac1T \sum_{\alpha, \beta, \mu} p_{\mu\beta}\, p_{\beta\alpha}\, R_\alpha\, D\bigl[\psi(t \mid \beta \to \mu)\, \big\|\, \psi(t \mid \beta \to \alpha)\bigr].$$

In particular $\dot S_{\mathrm{aff}} = 0$ when $J^{ss} = 0$, and for Poisson jumps (waiting times exponential with a rate depending only on the current state, a Markov process) every $D[\psi(t \mid \beta \to \mu)\,\|\,\psi(t \mid \beta \to \alpha)]$ vanishes, so $\dot S_{\mathrm{WTD}} = 0$.

## Context

Hidden internal states of a molecular motor make its observed stepping non-Markovian; when the steps are decimated to a semi-Markov process, the source uses this decomposition, with the bound $\dot S \ge \dot S_{\mathrm{KLD}}$ of its Eq. (1) (in which the source's $\dot S_{\mathrm{KLD}}$ includes the factor $k_B$; on this page, as in the source's Eqs. (3)–(4), $k_B = 1$), to detect irreversibility in stationary trajectories with zero current, where $\dot S_{\mathrm{WTD}}$ can be positive, from waiting-time statistics alone.

## Depends on

None.

## Proof depends on

None.

## Expansion

The source obtains the decomposition from the chain rule of relative entropy applied to the trajectory measures of the semi-Markov process (its Eq. (2), proved in its Methods), with the time-reversed trajectory defined as in its Fig. 5 and Methods. A complete expansion needs: the construction of the stationary semi-Markov trajectory measure on $[0, t]$ and of its time reverse, the existence of the divergence rate as $t \to \infty$ (renewal-reward argument with mean step duration $T$), and the chain-rule computation, including boundary terms that vanish in the rate. The second-order semi-Markov version for decimated networks (its Eq. (5) and the following) is a separate statement.

Proof leads: the relative-entropy chain rule for finite measures and Markov kernels is the pinned Mathlib theorem
`InformationTheory.klDiv_compProd_eq_add` (in `Mathlib/InformationTheory/KullbackLeibler/ChainRule.lean`). The
[renewal-reward theorem](../../../../Probability/point-processes/renewal-processes/renewal-reward-theorem.md) and
[elementary renewal theorem](../../../../Probability/point-processes/renewal-processes/elementary-renewal-theorem.md)
can be used after constructing regenerative cycles at returns to a fixed embedded state; individual jumps are not
independent renewal cycles. Compare the [renewal-reward averaging of fast promoter occupancy](../../../systems-biology/regulatory-and-signalling-circuits/fast-promoter-binding-limit-of-gene-oscillators/renewal-reward-averaging-of-fast-promoter-occupancy.md).
The stationary trajectory construction, regenerative-cycle argument and treatment of boundary terms remain prerequisites
to supply, rather than consequences asserted by these links alone.

## Sources

- I. A. Martínez, G. Bisker, J. M. Horowitz and J. M. R. Parrondo, "Inferring broken detailed balance in the absence of observable currents", *Nature Communications* 10(1) (2019), 3542, [doi.org](https://doi.org/10.1038/s41467-019-11051-w); published version read in the open-access publisher deposit in PMC, [pmc.ncbi.nlm.nih.gov](https://pmc.ncbi.nlm.nih.gov/articles/PMC6684597/), with the equations read as MathML: Eq. (1) and the section "Irreversibility in semi-Markov processes", Eqs. (2)–(4) and the text after Eq. (4).
