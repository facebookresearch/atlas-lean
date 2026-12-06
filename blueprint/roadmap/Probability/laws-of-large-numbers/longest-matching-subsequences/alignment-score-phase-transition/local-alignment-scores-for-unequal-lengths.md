# Local alignment scores for unequal lengths

In the i.i.d. model of Arratia and Waterman, let $M_{m,n}$ be the optimal local alignment score inside two prefixes of lengths $m$ and $n$. Use their ordinary match, mismatch and deletion scores, with forbidden moves interpreted as in the infinite-penalty model. Let $a$ be the growth constant for global alignment of equal-length prefixes. In the negative phase let $b$ be the logarithmic coefficient parameter defined from the equal-length global score's upper-tail rate in equation (8).

As both $m$ and $n$ tend to infinity, the Remark after Theorem 1 states that in the positive phase $M_{m,n}$ grows at least as fast as $a\min(m,n)$. In the negative phase its lower scale is $b\log\min(m,n)$ and its upper scale is $b\log(mn)$, in the same high-probability sense as the equal-length bounds. In particular, these are two bounds and need not give the same leading coefficient. The Remark points to the separate unequal-length exact-match result when both mismatch and deletion are forbidden.

## Depends on

- [I.i.d. letters from index 1](../iidletters.md)
- [Align Score](align-score.md)
- [Window](window.md)
- [Growth constant](growth-const.md)
- [Logarithmic coefficient](log-coeff.md)
- [Local alignment with infinite penalties](infinite-penalties-for-local-alignment.md)

## Proof depends on

- [Linear regime](tendsto-in-measure-local-score-div.md)
- [Logarithmic regime](tendsto-prob-local-score-log-window.md)
- [Large-deviation rate](rate-pos.md)

## Expansion

Define the rectangular local maximum and state the probability bounds with their slack. Use an equal-length square of side $\min(m,n)$ inside the rectangle for the lower estimates, and count possible start pairs in the full rectangle for the upper estimate. Keep the two logarithmic normalizations distinct and do not infer a common limit from the interval. Treat the exact-match coefficient as a separate statement with the balance assumptions of its own source.

## Sources

- R. Arratia and M. S. Waterman, [A phase transition for the score in matching random sequences allowing deletions](https://doi.org/10.1214/aoap/1177005208), *Ann. Appl. Probab.* **4** (1994), 200–225, Remark after Theorem 1 (p. 203) and Lemma 2 (pp. 206–209).
