# Non-explosion of IBM jump times

This page is about individual-based population models in which the population can grow through birth and entry events. It asks which growth condition on the birth and entry intensities makes sure that the population process has only finitely many events in every bounded time interval, so that a simulation of it stops.

**Model.** A population at time $t$ is the point measure $Z_t = \sum_{k=1}^{N_t} \delta_{I_k}$. Here $N_t$ is the number of individuals, $\delta_I$ is the unit mass at individual $I$, and each individual $I = (\tau, x)$ carries its birth date $\tau$ and characteristics $x$. The population changes through events $e$ of several types (birth, death, entry, exit, change of characteristics). A birth adds an individual of age $0$, and an entry adds an individual that is not of age $0$. An event type has a *Poisson* intensity when it occurs at a deterministic population-level rate $\mu^e(t)$. Otherwise it is *non-Poisson*: it occurs to an individual $I$ at time $t$ in a population $Z$ at the individual intensity $\lambda^e_t(I, Z)$, which is either $\lambda^e(t, I)$ (without interaction) or $\sum_{j} W^e(t, I, I_j)$ (with interaction, a sum of pairwise interaction kernels over the individuals $I_j$ of $Z$). A population of size $n$ is a measure $Z = \sum_{k=1}^{n} \delta_{I_k}$, and $\mathbb N = \{1, 2, \dots\}$. The population process is the solution of a stochastic differential equation driven by Poisson random measures. Its jump times $T_0 = 0 \le T_1 \le T_2 \le \dots$ are the times at which events occur.

**Lemma.** If for each birth or entry type $e$ with non-Poisson intensity there is $f^e : \mathbb N \to (0,\infty)$ with $\sum_{n\ge1} 1/(n f^e(n)) = \infty$ and $\lambda^e_t(I, Z) \le f^e(n)$ for every population of size $n$, then the jump times $T_n$ of the population process satisfy $T_n \to \infty$ almost surely.

## Proof sketch

Non-explosion follows by comparing the total population with a pure birth process (a counting process that moves from $n$ to $n+1$) of rates $n f^e(n)$, which is non-explosive exactly when $\sum 1/(n f^e(n)) = \infty$.

## Sources

- Daphné Giorgi, Sarah Kaakai and Vincent Lemaire, "Efficient simulation of individual-based population models", *Computo* (2024), <https://doi.org/10.57750/sfxn-1t05>. Preprint version: arXiv:2303.06183 (2023), Lemma lemma:nonExplosionSDE under Assumption Assumption:nonExplosion (Section "Stochastic Individual-Based Models (IBMs) in IBMPopSim"), <https://doi.org/10.48550/arXiv.2303.06183>.
