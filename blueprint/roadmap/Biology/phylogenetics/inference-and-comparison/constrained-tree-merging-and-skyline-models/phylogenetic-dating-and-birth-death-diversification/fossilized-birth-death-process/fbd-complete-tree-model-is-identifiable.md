# FBD complete tree model is identifiable

This page asks whether the speciation, extinction and fossil-sampling rate functions of the time-dependent fossilized birth–death (FBD) process can be recovered from the distribution of complete trees, which record every birth, death and sampling event of the process.

**Process.** Time runs backwards from the origin $t_0 > 0$ to the present $0$. Starting from one lineage, lineages independently speciate, go extinct and are sampled (fossils) at time-dependent rates $\lambda(t), \mu(t), \psi(t) \ge 0$, Lebesgue-integrable on $[0, t_0]$; sampled lineages stay in the process (sampled ancestors are possible). For complete trees, every lineage alive at the present is sampled.

**Complete trees.** A complete tree $T$ contains all lineages of the process and all their events. A complete tree with $N_0$ present-day taxa, $n$ death events at times $y_1, \dots, y_n$, $N_0 + n - 1$ branching events at times $x_1, \dots, x_{N_0+n-1}$ and $m$ sampling events at times $z_1, \dots, z_m$ has density

$$f_{\mathrm{compl}}(T) = \Psi(t_0) \prod_{i=1}^{N_0 + n - 1} \lambda(x_i)\Psi(x_i)
 \prod_{j=1}^{n} \frac{\mu(y_j)}{\Psi(y_j)} \prod_{k=1}^{m} \psi(z_k),
\qquad \Psi(t) = e^{-\int_0^t (\lambda + \mu + \psi)(u)\, du}.$$

**Identifiability.** A model is identifiable when the map from its parameters to its densities is injective; two densities count as equal when the set where they differ has Lebesgue measure zero.

**Theorem.** For fixed $t_0$, the map $(\lambda, \mu, \psi) \mapsto f_{\mathrm{compl}}$ is injective up to almost-everywhere equality of the rate functions: the time-dependent FBD complete tree model is identifiable.

## Expansion

For two rate triples $(\lambda_1, \mu_1, \psi_1)$ and $(\lambda_2, \mu_2, \psi_2)$ with no-event terms $\Psi_1$ and $\Psi_2$, equality of densities forces equality of the per-event factors almost everywhere, in particular $\lambda_1 \Psi_1 = \lambda_2 \Psi_2$, and the analogous identities for deaths and samples; comparing these pins down each rate.

## Sources

- K. Truman, T. G. Vaughan, A. Gavryushkin, A. S. Gavryushkina, "The Fossilized Birth-Death Model Is
  Identifiable", Systematic Biology 74 (2025) 112-123, Theorem 2, <https://doi.org/10.1093/sysbio/syae058>
  (PMC11997801).
