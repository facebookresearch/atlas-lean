# Alignment Score Phase Transition

The local alignment score has two different growth regimes as the mismatch and deletion penalties vary. For two independent sequences of i.i.d. letters from the same law, assume $0<\Pr(A_1=B_1)<1$. Score equal aligned letters by $+1$, unequal aligned letters by $-\mu$, and each deleted letter by $-\delta$. The global score $S_t$ optimizes an alignment of the two length-$t$ prefixes; the local score $M_n$ optimizes over pairs of nonempty contiguous regions in the length-$n$ prefixes. The sign of $a(\mu,\delta)=\lim_t \mathbb E[S_t]/t$ determines the regime away from its zero level.

For finite penalties, when $a>0$, both $M_n/n$ and $S_n/n$ tend in probability to $a$. When $a<0$, the large-deviation rate for the global score determines a positive constant $b$. For each $\varepsilon>0$, the probability that $M_n/\log n$ lies between $(1-\varepsilon)b$ and $(2+\varepsilon)b$ tends to one. The lower estimate uses independent blocks, so this interval does not establish a single limiting logarithmic coefficient. The penalty estimates below describe continuity and a diagonal crossing at the zero level, not a growth rate at that level.

Arratia and Waterman also allow infinite penalties to forbid particular moves. If both penalties are infinite, the local score is the [longest exact match](../longest-match-shifts/longest-match.md) when at least one pair of letters agrees, and is $-\infty$ otherwise. If mismatches are forbidden and deletions are free, the global score is the longest common subsequence length.

The [original paper](https://doi.org/10.1214/aoap/1177005208) gives the main result in Theorem 1, the penalty estimates in Lemma 1, and the logarithmic and linear regimes in Lemmas 2 and 3. The Remark after Theorem 1 covers unequal lengths; Sections 4 and 5 extend the model to general scoring and Markov letters. Conjectures 1–4 are posed separately in Section 2.

- [Is Alignment](is-alignment.md)
- [Align Score](align-score.md)
- [Optimal alignment score](opt-score.md)
- [Window](window.md)
- [Local score](local-score.md)
- [Global Score](global-score.md)
- [M](m.md)
- [Growth constant](growth-const.md)
- [Rate function](rate.md)
- [Logarithmic coefficient](log-coeff.md)
- [The growth constant exists](tendsto-global-score-div.md)
- [Linear regime](tendsto-in-measure-local-score-div.md)
- [Logarithmic regime](tendsto-prob-local-score-log-window.md)
- [Large-deviation rate](rate-pos.md)
- [Optimal alignment score under a joint penalty increase](opt-score-penalty-increase-bound.md)
- [Continuity of the growth constant in the penalties](growth-constant-continuity-in-the-penalties.md)
- [Strict sign crossing of the growth constant](strict-sign-crossing-of-the-growth-constant.md)
- [Local alignment with infinite penalties](infinite-penalties-for-local-alignment.md)
- [Local alignment scores for unequal lengths](local-alignment-scores-for-unequal-lengths.md)
- [Local alignment with general scores and gap costs](local-alignment-with-general-scores-and-gap-costs.md)
- [Local alignment of two finite Markov chains](local-alignment-of-markov-chains.md)
- [Conjecture: strict decrease in the individual alignment penalties](conjecture-strict-coordinate-decrease.md)
- [Conjecture: sharp logarithmic alignment coefficient](conjecture-sharp-logarithmic-alignment-coefficient.md)
- [Conjecture: unique optimal alignment deviation level](conjecture-unique-optimal-alignment-deviation-level.md)
- [Conjecture: lengths of optimal alignment windows](conjecture-lengths-of-optimal-alignment-windows.md)
