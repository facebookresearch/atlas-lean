# Kalai's formula for the probability of a Condorcet winner

Consider a three-candidate Condorcet election on candidates $a, b, c$ with $n$ voters, decided by a rule $f : \{-1, 1\}^n \to \{-1, 1\}$: each voter ranks the three candidates, and for each of the pairs $a$ vs. $b$, $b$ vs. $c$ and $c$ vs. $a$ the rule $f$ is applied to the vector whose $i$-th entry is $+1$ if voter $i$ prefers the first candidate of the pair and $-1$ otherwise. A *Condorcet winner* is a candidate who wins both of its pairwise elections. Under the impartial culture assumption (the voters choose their rankings independently and uniformly among the six strict rankings), the probability that there is a Condorcet winner is exactly

$$\frac34 - \frac34\,\mathrm{Stab}_{-1/3}[f],$$

where $\mathrm{Stab}_\rho$ is the noise stability on the Boolean cube.

## Remarks

Having a Condorcet winner is the same as the three pairwise outcomes not forming a cycle.

## Depends on

- [Noise stability on the Boolean cube](../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/bool-noise-stab.md)

## Proof depends on

None beyond the statement prerequisites; the proof of Theorem 2.56 in O'Donnell's book expands the not-all-equal predicate in the Fourier basis and evaluates the pairwise correlations of the vote vectors, using only the definition of noise stability.

## Sources

- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014; author's corrected electronic edition with unchanged numbering, <https://arxiv.org/abs/2105.10386>. Theorem 2.56 and its proof (Section 2.5).
- G. Kalai, "A Fourier-theoretic perspective on the Condorcet paradox and Arrow's theorem", *Advances in Applied Mathematics* 29 (2002), 412–426, <https://doi.org/10.1016/S0196-8858(02)00023-4>. The original source of the formula.
