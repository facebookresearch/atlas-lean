# Individual and macro reproduction numbers agree

In an SIR epidemic that spreads at mixing events, with sideward contact tracing, two reproduction numbers can be defined. One counts the offspring of single infectives in the sibling-dependent branching process, and the other counts the offspring of sibling groups as macro-individuals. This page compares the two.

**Model (SIR epidemic with mixing groups).** In a population of size $n$, mixing events occur at rate $n\beta$; each gathers $C^{(n)}$ individuals chosen uniformly at random, with $C^{(n)} \to C$ in distribution, $P(C = c) = p_C(c)$ for $c \ge 2$, and finite mean $\mu_C$. In an event of size $c$ each infective infects each susceptible present independently with probability $\pi_c$. Infectives recover at rate $\gamma$ and are diagnosed (and isolated) at rate $\delta$. **Sideward tracing:** when an individual is diagnosed, the event at which they were infected is detected, and each other individual infected at that same event is traced independently with probability $p \in [0,1]$ and removed if still infectious (the infector and the index case's own infectees are not traced).

**Early-phase approximation.** As $n \to \infty$ with a fixed number $m$ of initial infectives, an infective joins mixing events at rate $\beta\mu_C$, the size of such an event is size-biased, $P(\tilde C = c) = c\,p_C(c)/\mu_C$, and the number infected at it is $\tilde Z \sim \mathrm{MixBin}(\tilde C - 1, \pi_{\tilde C})$. With tracing, individuals infected at the same event (a *sibling group*) have dependent lifetimes, so the infective process is a branching process with sibling dependence.

**Sibling-group (macro) process.** The number $Y(t)$ of still-infectious members of a sibling group, $Y(0) \sim \tilde Z$, is a Markov jump process absorbed at $0$ with rates, for $i \ge 1$,

$$q_{i,i-1} = i\gamma + i\delta(1-p)^{i-1}, \qquad q_{i,j} = i\delta\binom{i-1}{i-j-1}(1-p)^{j}p^{\,i-j-1}\quad (0 \le j \le i-2).$$

Sibling groups are independent and form a Crump–Mode–Jagers process $\mathcal M$ in which a group of current size $Y(t)$ produces new groups at rate $\beta\mu_C Y(t)$. Write $Y_0 = Y(0)$ for the initial size of a sibling group and $H$ for the number of sibling groups that one sibling group produces. The macro reproduction number $R_e = E[H]$ is the mean number of sibling groups produced by one sibling group.

**Proposition.** If $G_{CT}$ is the number of mixing events a typical infective (in the traced process) attends while infectious, the individual reproduction number $R_e^{(ind)} = E[G_{CT}]\,E[\tilde Z]$ equals $R_e$.

## Proof sketch

The initial size $\tilde Y_0$ of the sibling group that contains a typical infective has the size-biased law $P(\tilde Y_0 = i) = iP(Y_0 = i)/E[Y_0]$, and $i\,E[G_{CT}\mid \tilde Y_0 = i] = E[H \mid Y_0 = i]$. Summing gives $E[G_{CT}] = E[H]/E[\tilde Z]$.

## Sources

- Dongni Zhang and Martina Favero, "Sideward Contact Tracing in an Epidemic Model with Mixing Groups", *Methodology and Computing in Applied Probability* 27 (2025), 33, <https://doi.org/10.1007/s11009-025-10160-y>. Preprint version: arXiv:2407.11622 (2024), Proposition 5.2, <https://doi.org/10.48550/arXiv.2407.11622>.
