# Kalai's formula for the probability of a Condorcet winner

Consider a three-candidate Condorcet election on candidates `$a, b, c$` with `$n$` voters, decided by a rule `$f : \{-1, 1\}^n \to \{-1, 1\}$`: each voter ranks the three candidates, and for each of the pairs `$a$` vs. `$b$`, `$b$` vs. `$c$` and `$c$` vs. `$a$` the rule `$f$` is applied to the vector whose `$i$`-th entry is `$+1$` if voter `$i$` prefers the first candidate of the pair and `$-1$` otherwise. In the Lean statement, `$n \in \mathbb{N}$`, candidates `$a,b,c$` are represented by `$0,1,2 \in \mathrm{Fin}\,3$`, and a strict ranking is a permutation assigning each candidate its position, with smaller positions preferred. Boolean values represent signs, with `true` meaning `$+1$` and `false` meaning `$-1$`. In each fixed oriented pair, a positive output means the first candidate wins and a negative output means the second; reverse-pair outcomes are the opposites of these outcomes. A _Condorcet winner_ is a candidate who wins both of its pairwise elections. Under the impartial culture assumption (the voters choose their rankings independently and uniformly among the six strict rankings), the probability that there is a Condorcet winner is exactly

$$\frac34 - \frac34\,\mathrm{Stab}_{-1/3}[f],$$

where `$\mathrm{Stab}_\rho$` is the noise stability on the Boolean cube.

## Expansion

Statement prerequisites:

- [Noise stability on the Boolean cube](../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/bool-noise-stab.md)

Proof prerequisites:

None beyond the statement prerequisites; the proof of Theorem 2.56 in O'Donnell's book expands the not-all-equal predicate in the Fourier basis and evaluates the pairwise correlations of the vote vectors, using only the definition of noise stability.

## Sources

- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014; author's corrected electronic edition with unchanged numbering, <https://arxiv.org/abs/2105.10386>. Theorem 2.56 and its proof (Section 2.5).
- G. Kalai, "A Fourier-theoretic perspective on the Condorcet paradox and Arrow's theorem", *Advances in Applied Mathematics* 29 (2002), 412–426, <https://doi.org/10.1016/S0196-8858(02)00023-4>. The original source of the formula.
