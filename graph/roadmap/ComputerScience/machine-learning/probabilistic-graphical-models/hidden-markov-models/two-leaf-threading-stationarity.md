# Full two-leaf rethreading preserves the DSMC posterior

Fix a [two-leaf discretized sequentially Markov coalescent](two-leaf-dsmc-threading-weights.md)
with observed columns $x_0,\ldots,x_T$, $T\ge 0$, and $L=\sum_{z,r}W(z,r)>0$. Its posterior
$\Pi$ is on **both** the root-index path $z$ and the boundary marks $r$. Remove a fixed leaf
from the current history, retaining the single branch at every site and no cuts. Keep the data
and parameters fixed. Perform the following update:

1. Apply [forward filtering with backward sampling](backward-sampling-rows.md) to the
   [coalescence HMM](two-leaf-coalescence-hmm.md) with the new cuts summed out. Read the root
   indices $z'$ from the sampled states.
2. Draw all marks $r'$ afresh, independently given $z'$, from the
   [conditional recombination rows](two-leaf-conditional-recombinations.md). Use any probability
   law on marks on a null conditioning event.

For every current two-leaf history $g$ and candidate $g'=(z',r')$, the update kernel satisfies

$$
Q(g,g')=\frac{W(z',r')}{L}=\Pi(g'),\qquad
\sum_g\Pi(g)Q(g,g')=\Pi(g').
$$

Here the retained one-leaf history is unique. The assertion concerns the full single-leaf
update, not a sampler that keeps the old marks, a floating-point implementation or the
continuous coalescent.

## Depends on

- [Two-leaf threading weights in the discretized coalescent](two-leaf-dsmc-threading-weights.md)
- [Backward sampling from forward weights](backward-sampling-rows.md)
- [Summing out recombinations gives the two-leaf threading HMM](two-leaf-coalescence-hmm.md)
- [Conditional recombinations for a two-leaf threading](two-leaf-conditional-recombinations.md)

## Proof depends on

- [Exact posterior path sampling](ffbs-posterior-path-law.md): the first draw gives $w(z')/L$.
  Only for $w(z')>0$ is it necessary to multiply by $W(z',r')/w(z')$. Otherwise both the
  sampling mass and every $W(z',r')$ are zero.
- [A Gibbs update of a path block preserves the target](gibbs-path-block.md): the block here
  includes the marks, and the retained variable takes a single value.

## Remarks

The source's claims beyond the statement above. In the general multi-sequence setting,
sequentially adding leaves conditions intermediate histories on only part of the data and is
an initialization scheme, not in general a posterior draw (Rasmussen et al., p. 6). The
state-dependent subtree selection of pp. 6–7 needs a Hastings correction, unlike the fixed
single-leaf update.

## Sources

- M. D. Rasmussen, M. J. Hubisz, I. Gronau and A. Siepel,
  [*Genome-wide inference of ancestral recombination graphs*](https://journals.plos.org/plosgenetics/article?id=10.1371/journal.pgen.1004342),
  PLOS Genetics 10(5) (2014), e1004342, pp. 5–7, Figure 3 and the single-sequence Gibbs update;
  pp. 19–21, equations (17)–(24), for the joint conditional obtained by the two successive
  samples. Here the retained graph is the one-sequence graph of p. 6.
