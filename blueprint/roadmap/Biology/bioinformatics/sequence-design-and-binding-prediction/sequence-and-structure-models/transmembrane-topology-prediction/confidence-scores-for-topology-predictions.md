# Confidence scores for topology predictions

This page defines the confidence values that a two-stage posterior-Viterbi topology predictor attaches to its prediction. There is one value for the predicted protein type, one for each predicted segment, and, for transmembrane proteins, one for the predicted topology as a whole.

**Setting.** A hidden Markov model (or dynamic Bayesian network) for a protein sequence $o = o_1 \dots o_N$ of length $N$ has hidden states $s_i$ ($i = 1, \dots, N$). Each state is mapped to a topology label $\ell(s_i)$ (signal peptide, cytoplasmic, membrane helix, non-cytoplasmic). The two-stage decoder first computes the posterior label marginals $\pi_i(a) = \Pr(\ell(s_i) = a \mid o)$ by the forward–backward algorithm. A grammar-constrained Viterbi recursion then outputs an admissible label sequence $\hat\lambda$. A segment of $\hat\lambda$ is a maximal run of consecutive positions $j, \dots, k$ with the same label, and that label is the segment's assigned label. Membrane segments are the segments labelled membrane helix. The terminal segments are the segments that contain position $1$ (N-terminal) or position $N$ (C-terminal). The model also carries a summary variable $y_i$ whose value is one of four protein types: globular, signal peptide plus globular, transmembrane, and signal peptide plus transmembrane. It starts at globular, and at each position it combines its previous value with the current label. So $y_i$ records whether the path up to position $i$ contains a signal peptide and whether it contains a membrane segment that is not a signal peptide. Its value $y_N$ at the last position is the protein type of the whole path. The predicted protein type $\hat y$ is the protein type of the decoded sequence $\hat\lambda$.

**Definition.** Confidence measures follow from the same marginals: the protein-type posterior (globular, signal peptide plus globular, transmembrane, signal peptide plus transmembrane) from a summary variable propagated to the last position, a per-segment score equal to the mean of $\pi_i$ over the segment for its assigned label, and, only for proteins whose predicted type $\hat y$ is transmembrane or signal peptide plus transmembrane, a topology score equal to the minimum segment score over membrane and terminal segments. That is, the protein-type posterior of type $t$ is $\Pr(y_N = t \mid o)$, and the confidence in the predicted type is $\Pr(y_N = \hat y \mid o)$. The score of a segment $j, \dots, k$ with assigned label $a$ is $\frac{1}{k-j+1}\sum_{i=j}^{k} \pi_i(a)$.

## Depends on

- [Two-stage posterior-Viterbi topology decoder](two-stage-posterior-viterbi-topology-decoder.md)

## Proof depends on

None.

## Sources

- Reynolds SM, Käll L, Riffle ME, Bilmes JA, Noble WS, "Transmembrane topology and signal peptide prediction using dynamic bayesian networks" (2008), Methods, "Confidence Scores", <https://doi.org/10.1371/journal.pcbi.1000213>, PMCID PMC2570248.
