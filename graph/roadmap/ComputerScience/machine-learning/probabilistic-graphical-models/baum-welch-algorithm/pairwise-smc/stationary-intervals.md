# Stationary interval discretization of pairwise coalescence times

Consider an ideal pairwise coalescence time at a fixed spacing of genomic
bins. Supply a Markov kernel $R$ on $[0,\infty)$ for that spacing and an
invariant probability law $\nu$, so $\int R(s,B)\,\nu(ds)=\nu(B)$ for
every Borel set $B$. The kernel is not the transition conditional on a
recombination. Take $K\ge 0$ integral, finite cut points
$0=\tau_0<\cdots<\tau_K$ and $\tau_{K+1}=\infty$. The states are
$I_i=[\tau_i,\tau_{i+1})$ for $0\le i\le K$, including the entire tail.

The target is a finite hidden Markov model with initial masses
$\pi_i=\nu(I_i)$. For $\pi_i>0$ the proposed transition and binary
emission weights are

$$
P_{ij}=\frac{1}{\pi_i}\int_{I_i}R(s,I_j)\,\nu(ds),\qquad
e_i(0)=\frac{1}{\pi_i}\int_{I_i}e^{-\theta s}\,\nu(ds),\qquad
e_i(1)=1-e_i(0).
$$

Here $\theta\ge 0$ includes the bin length. The ideal observation is
whether a Poisson mutation count of mean $\theta s$ at a single time $s$
is nonzero. At zero mass allow an arbitrary probability row for $P$ and
use $e_i(0)=1$, $e_i(1)=0$. Given the hidden path, take the observations
independently, with weight one at positions masked as missing in advance.
The likelihood sought is that of this construction, not of the original
continuous process after hiding its precise times.

## Expansion

- For a stationary chain $(T_b)_{b\ge 0}$ with law $\nu$ and kernel $R$, identify the two-bin law of the labels $W_b=i$ when $T_b\in I_i$, and prove $\pi P=\pi$ by the order-one block identity, including arbitrary rows at zero mass.
- For positive piecewise-constant relative sizes $\lambda_i$ on $I_i$, set $H(t)=\int_0^t du/\lambda(u)$ and recover the masses $e^{-H(\tau_i)}-e^{-H(\tau_{i+1})}$ when $\nu$ is the corresponding pairwise coalescent law, taking $e^{-H(\infty)}=0$.
- In particular, for $\nu=\mathrm{Exp}(1)$ check the finite masses $e^{-\tau_i}-e^{-\tau_{i+1}}$ for $i<K$ and the tail mass $e^{-\tau_K}$, including $K=0$.
- Evaluate the conditional emission averages on finite and unbounded intervals, including $\theta=0$.
- Relate the masked likelihood to the finite forward and forward-backward sums, with likelihood one for an empty sequence.
- For comparison only, take the one-event step proposed in Li and Durbin's technical note, with scaled recombination rate $\rho>0$, conditional recombination density $q$ and point mass $\delta_s$ at $s>0$:

    $$R_\rho(s,dt)=e^{-\rho s}\delta_s(dt)+(1-e^{-\rho s})q(t\mid s)\,dt.$$

    For unit relative size, check the note's candidate stationary density for $R_\rho$ on $(0,\infty)$, proportional to $t e^{-t}/(1-e^{-\rho t})$, before comparing interval masses and representative-time emissions with the ideal construction.

## Depends on

- [Time grid and hidden states of PSMC](time-grid.md)
- [PSMC observations from a diploid consensus](bin-observations.md)
- [PSMC transition density conditional on recombination](recombination-density.md)
- [Pairwise sequentially Markov coalescents SMC and SMC′](../../../../../Biology/coalescent-theory/two-locus-coalescent/sequentially-markov-coalescent-smc-smc-pairwise.md)
- [Markov chain with respect to a filtration](../../../../../Probability/markov-chains/chapman-kolmogorov-equations/is-markov-chain.md) for the input process with its natural filtration.
- [Cumulative coalescence intensity](../../../../../Biology/coalescent-theory/site-frequency-spectrum/site-frequency-spectrum-under-variable-populatio/cum-rate.md)
- [Stochastic matrix](../../../../../Probability/markov-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Stationary distribution](../../../../../Probability/markov-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)
- [Hidden Markov model](../../hidden-markov-models/hmm.md)
- [Likelihood of the observations](../../hidden-markov-models/likelihood.md)

## Proof depends on

- [Invariant block law of the Markov approximation](invariant-block-law.md)
- [Mass at infinity, density and mean of the pairwise coalescence time under a variable population size](../../../../../Biology/coalescent-theory/site-frequency-spectrum/site-frequency-spectrum-under-variable-populatio/pair-coalescence-time-under-variable-size.md)
- [The forward algorithm computes the likelihood](../../hidden-markov-models/likelihood-eq-sum-forward.md)
- [The likelihood from the forward and backward variables](../../hidden-markov-models/likelihood-eq-sum-forward-mul-backward.md)

## Related topics

- [The number of segregating sites is conditionally Poisson](../../../../../Biology/coalescent-theory/site-frequency-spectrum/poisson-mutation-on-the-kingman-genealogy/has-cond-distrib-seg-sites-of-mutation.md) for mutation on a Kingman genealogy.

## Sources

- H. Li and R. Durbin, [*Inference of Human Population History From Whole Genome Sequence of A Single Individual*](https://pmc.ncbi.nlm.nih.gov/articles/PMC3154645/), PMC author manuscript, Fig. 1a and Online Methods, [PSMC overview](https://pmc.ncbi.nlm.nih.gov/articles/PMC3154645/#S7), for discretization and the missing weight, not a proof for arbitrary invariant kernels; published version: *Nature* 475 (2011), 493–496 (not read; unverified).
- B. C. Geiger, [*A Sufficient Condition for a Unique Invariant Distribution of a Higher-Order Markov Chain*](https://arxiv.org/pdf/1611.05219v2), arXiv version 2, §2, Definition 2 and Lemma 1, pp. 4–5, for stationary finite labels with uniform rows at null histories; published version: *Statistics & Probability Letters* 130 (2017) (not read; unverified).
- H. Li and R. Durbin, [*The Pairwise Sequentially Markovian Coalescent Model*](https://github.com/lh3/psmc/blob/82fa2ada83ee463fe1251b562ae3d60e82d7ad6a/psmc.tex#L180-L234), unrefereed technical note dated 24 January 2008, lines 180–234 and 401–479, for the proposed one-event and interval formulae to compare. The [PSMC implementation](https://github.com/lh3/psmc/blob/82fa2ada83ee463fe1251b562ae3d60e82d7ad6a/core.c#L95-L125), `psmc_update_hmm`, lines 95–125, supplies the numerical comparison, not a proof of the ideal construction.
