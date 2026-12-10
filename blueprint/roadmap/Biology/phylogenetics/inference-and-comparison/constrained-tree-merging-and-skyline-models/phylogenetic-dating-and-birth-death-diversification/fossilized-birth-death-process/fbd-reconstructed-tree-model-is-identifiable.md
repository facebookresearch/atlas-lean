# FBD reconstructed tree model is identifiable

This page asks whether the rate functions and the present-day sampling probability of the time-dependent fossilized birth–death (FBD) process can be recovered from the distribution of reconstructed trees, which keep only the lineages that leave a sample.

**Process.** Time runs backwards from the origin $t_0 > 0$ to the present $0$. Starting from one lineage, lineages independently speciate, go extinct and are sampled (fossils) at time-dependent rates $\lambda(t), \mu(t), \psi(t) \ge 0$, Lebesgue-integrable on $[0, t_0]$; sampled lineages stay in the process (sampled ancestors are possible), and extant lineages are sampled at the present with probability $\rho_0$.

**Reconstructed trees.** Let $E(t)$ be the probability that a lineage alive at time $t$ leaves no sampled descendant:

$$\frac{dE}{dt} = -(\lambda + \mu + \psi) E + \lambda E^2 + \mu, \qquad E(0) = 1 - \rho_0 ,$$

which has a unique extended solution on $[0, t_0]$ if $\int_0^t \lambda(s) e^{-\int_0^s (\lambda - \mu - \psi)(u)\,du}\, ds < \infty$ for all $t \in [0, t_0]$ and either $\rho_0 > 0$ or $\psi(0) > 0$ with the rates continuous at $0$. A reconstructed tree $T$ (observed lineages only) with $M_0$ sampled extant species, $M_0 + n - 1$ branching events at times $x_1, \dots, x_{M_0+n-1}$, $n$ sampling events at tips at times $y_1, \dots, y_n$ and $m$ sampled ancestors at times $z_1, \dots, z_m$ has density

$$f_{\mathrm{rec}}(T) = \rho_0^{M_0} \Phi(t_0) \prod_{i=1}^{M_0 + n - 1} \lambda(x_i)\Phi(x_i)
 \prod_{j=1}^{n} \frac{\psi(y_j) E(y_j)}{\Phi(y_j)} \prod_{k=1}^{m} \psi(z_k),
\qquad \Phi(t) = e^{\int_0^t (2\lambda E - \lambda - \mu - \psi)(u)\, du},$$

and the density of reconstructed trees conditioned on at least one sample is $f_{\mathrm{rec}}(T)/(1 - E(t_0))$.

**Identifiability.** A model is identifiable when the map from its parameters to its densities is injective; two densities count as equal when the set where they differ has Lebesgue measure zero.

**Theorem.** For fixed $t_0$, if the conditions above hold and $\psi(t) > 0$ for almost all $t$, the time-dependent FBD reconstructed tree model with parameters $(\lambda, \mu, \psi, \rho_0)$ is identifiable.

## Expansion

For reconstructed trees, the key device is the **pulled rates**

$$\tilde\lambda = \lambda (1 - E), \qquad \tilde\mu = \frac{\psi E}{1 - E}, \qquad \tilde\psi = \psi,
\qquad \tilde\rho_0 = 1,$$

a one-to-one transformation when $\psi > 0$ (which makes $E < 1$ on $(0, t_0]$). The conditioned density of reconstructed trees under the original rates equals the density of complete trees under the pulled rates, so equal reconstructed-tree distributions give equal pulled rates by [the complete-tree theorem](fbd-complete-tree-model-is-identifiable.md) and hence equal original rates. This contrasts with the birth–death and birth–death-sampling models in which sampling removes lineages: there, whole congruence classes of rate functions give the same reconstructed-tree distribution. Sampled ancestors carry the information that breaks the congruence.

## Sources

- K. Truman, T. G. Vaughan, A. Gavryushkin, A. S. Gavryushkina, "The Fossilized Birth-Death Model Is
  Identifiable", Systematic Biology 74 (2025) 112-123, Theorem 4, <https://doi.org/10.1093/sysbio/syae058>
  (PMC11997801).
