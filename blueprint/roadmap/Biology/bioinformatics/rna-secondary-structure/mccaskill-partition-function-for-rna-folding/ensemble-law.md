# Law of a structure ensemble

For a structure ensemble $\mathcal E$ of the sequence $s$
(`SparseSankoff.Ensemble`: nonnegative weights $w$ on a finite set $S$ of secondary structures of
$s$) whose total weight $Z = \sum_{Q \in S} w(Q)$ is positive, the probability law on the secondary
structures of $s$ that gives the structure $P$ the probability $w(P) / Z$ if $P \in S$ and $0$
otherwise, the ensemble probability that a structure of $\mathcal E$ is $P$ (`Ensemble.prob`). The
source's version: Li and Reidys take the Boltzmann distribution $p(s) = e^{-E(s)/RT} / Z$ on all
secondary structures, with $E(s)$ the free energy of $s$, or a sample of $N$ structures with
$p(s) = f(s) / N$ for the multiplicity $f(s)$ of $s$.

## Sources

- T. J. X. Li and C. M. Reidys, *On an enhancement of RNA probing data using Information Theory*, arXiv:1909.05744 (2019), Section 2.2 (the structure ensemble as a discrete probability space on the secondary structures, and its samples).
