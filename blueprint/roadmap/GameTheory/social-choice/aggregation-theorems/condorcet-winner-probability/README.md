# Probability of a Condorcet winner

In a three-candidate election decided pairwise by a rule $f : \{-1, 1\}^n \to \{-1, 1\}$, with voters choosing their rankings independently and uniformly at random, the probability that some candidate wins both of its pairwise elections is exactly $\tfrac34 - \tfrac34\,\mathrm{Stab}_{-1/3}[f]$.

## Idea

Each voter's ranking gives a triple of pairwise votes that are not all equal, and there is a Condorcet winner exactly when the three pairwise outcomes are not all equal. Expanding the not-all-equal predicate in the Fourier basis turns this probability into pairwise correlations of the outcomes, and under impartial culture the votes for two different pairs are $(-1/3)$-correlated. So the chance of avoiding the Condorcet paradox is governed by the noise stability of the rule, the link behind Kalai's Fourier-analytic proof of Arrow's theorem and its quantitative versions; it makes [Arrow's impossibility theorem](../../arrow-s-impossibility-theorem/README.md) a statement about noise stability.

## Statements

- [Kalai's formula for the probability of a Condorcet winner](kalais-formula-for-condorcet-winners.md)
- [Probability of a rational outcome for low-influence rules](rational-outcome-probability-bound.md): majority's noise stability bounds every low-influence rule

## Sources

- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014; author's corrected electronic edition with unchanged numbering, <https://arxiv.org/abs/2105.10386>.
- G. Kalai, "A Fourier-theoretic perspective on the Condorcet paradox and Arrow's theorem", *Advances in Applied Mathematics* 29 (2002), 412–426, <https://doi.org/10.1016/S0196-8858(02)00023-4>.
- E. Mossel, R. O'Donnell and K. Oleszkiewicz, "Noise stability of functions with low influences: invariance and optimality", *Annals of Mathematics* 171(1) (2010), 295–341, <https://annals.math.princeton.edu/2010/171-1/p05>; extended abstract in *Proceedings of the 46th Annual IEEE Symposium on Foundations of Computer Science* (FOCS 2005), 21–30.
