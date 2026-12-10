# Synchronization map of conditional modes

This page concerns a stochastic system whose states split into external, blanket and internal states that form a Markov blanket. It asks when the most likely internal state given a blanket state can be read as encoding the most likely external state given that same blanket state.

**Setting.** States $x \in \mathbb{R}^d$ follow a Langevin equation $\dot x = f(x) + \omega$, where $f$ is the drift and $\omega$ is Gaussian white noise, and the associated Fokker–Planck equation has a non-equilibrium steady-state (NESS) density $p(x)$. The state is partitioned as $x = (\eta, b, \mu)$ into external states $\eta$, blanket states $b$ and internal states $\mu$, and the partition is assumed to be a *Markov blanket*: the NESS density factorizes as

$$p(\mu, \eta, b) = p(\mu \mid b)\,p(\eta \mid b)\,p(b),$$

i.e. internal and external states are conditionally independent given blanket states. Here $p(\mu \mid b)$ and $p(\eta \mid b)$ are the conditional densities of internal and external states given the blanket state $b$, and $p(b)$ is the marginal density of blanket states. This is a hypothesis on the partition, not a consequence of the Langevin dynamics. Let $\hat\mu_b = \arg\max_\mu p(\mu \mid b)$ and $\hat\eta_b = \arg\max_\eta p(\eta\mid b)$ be the conditional internal and external modes.

**Theorem.** When the map $b \mapsto \hat\mu_b$ is injective on the blanket states considered, there is a map $\sigma$ with

$$\sigma(\hat\mu_b) = \hat\eta_b,$$

so that each internal conditional mode parametrizes a belief about the external conditional mode.

## Depends on

None.

## Proof depends on

None.

## Expansion

The synchronization map exists precisely when distinct blanket states with the same internal mode also share the external mode, which is guaranteed by injectivity of $b\mapsto\hat\mu_b$. Internal states flowing on variational free energy share their fixed points with the flow on surprisal, and mode matching through $\sigma$ is the sense in which the system "infers" its environment; in linear systems the external mode has no dynamics and the statement reduces to static Bayesian estimation.

## Sources

- M. J. D. Ramstead, D. A. R. Sakthivadivel, C. Heins, M. Koudahl, B. Millidge, L. Da Costa, B. Klein, K. J. Friston, "On Bayesian mechanics: a physics of and by beliefs", Interface Focus 13(3) (2023) 20220029, Section 3.3 (approximate Bayesian inference lemma and synchronization map), <https://doi.org/10.1098/rsfs.2022.0029>, PMCID PMC10198254.
