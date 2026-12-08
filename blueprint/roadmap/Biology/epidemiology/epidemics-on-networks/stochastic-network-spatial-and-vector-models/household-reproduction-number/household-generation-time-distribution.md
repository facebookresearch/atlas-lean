# Household generation-time distribution

This page concerns a household model of an emerging epidemic, where infection spreads within households and by random mixing between households. It asks how the time from the infection of one household to its infection of another household is distributed, and what the mean of that time is.

**Setting.** In the household model with Reed–Frost within-household chains and size-biased household sizes, let $\mu_i$ be the expected number of cases in generation $i$ of a typical infected household ($\mu_1 = 1$, $\mu = \sum_i \mu_i$). Each infected individual infects on average $R_G$ people outside its household, with between-household infectiousness $\beta_G(\tau) = R_G\, w(\tau)$. Here $\tau$ is the time since that individual was infected, and $w$ is the generation-time density (with $\int_0^\infty w = 1$). Within-household generation gaps are also drawn from $w$. Let $w^{[i]}$ denote the $i$-fold convolution power of $w$ ($w^{[0]} = \delta_0$, the unit point mass at time 0). Let $\tau_*$ be the time since the household's index case was infected. The household generation-time density $w_*(\tau_*)$ is the density of the time from the infection of a household to its infection of another household, and $T_g^*$ is its mean.

**Proposition.** The household generation-time density is $w_*(\tau_*) = \frac{1}{\mu}\sum_i \mu_i\, w^{[i]}(\tau_*)$, with mean $T_g^* = T_g \sum_i i\, \mu_i / \mu$, where $T_g$ is the mean of $w$.

## Depends on

- [Reed–Frost chain probabilities in size-biased households](reed-frost-chain-probabilities-in-size-biased-households.md)

## Proof depends on

None.

## Expansion

A generation-$i$ case is infected at a time distributed as $w^{[i-1]}$ after the household's index case. It then infects outside the household with profile $R_G w$, so its contribution to the household's outward infectiousness is $R_G (w^{[i-1]} * w) = R_G w^{[i]}$. Summing over the household gives the household infectiousness $R_G \sum_i \mu_i w^{[i]}$, whose normalized shape is $w_*$.

## Sources

- C. Fraser, *Estimating individual and household reproduction numbers in an emerging epidemic*, PLoS ONE (2007). <https://doi.org/10.1371/journal.pone.0000758> (PMCID: PMC1950082). Methods, Equations (34)–(35).
