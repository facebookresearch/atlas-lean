# Conjecture: strict decrease in the individual alignment penalties

For two independent i.i.d. letter sequences with a common law and $0<\Pr(A_1=B_1)<1$, let $a(\mu,\delta)$ be the global alignment growth constant for a penalty $\mu$ per mismatch and $\delta$ per deleted letter. Arratia and Waterman's Conjecture 1 says that, for finite $\mu,\delta,\varepsilon>0$,

$$a(\mu,\delta+\varepsilon)<a(\mu,\delta),\qquad
a(\mu+\varepsilon,\delta)<a(\mu,\delta)\quad\text{if }2\delta>\mu.$$

The source poses these strict coordinate inequalities as a conjecture. The strict diagonal estimate does not give either of them; for $2\delta<\mu$, replacing a mismatch by deleting both letters already avoids that mismatch penalty.

## Depends on

- [I.i.d. letters from index 1](../iidletters.md)
- [Align Score](align-score.md)
- [Growth constant](growth-const.md)

## Expansion

Keep the deletion and mismatch inequalities separate and preserve the strict parameter restriction $2\delta>\mu$ on the second. Any page asserting a resolution needs a source settling that resolution, rather than only the original posing source.

## Sources

- R. Arratia and M. S. Waterman, [A phase transition for the score in matching random sequences allowing deletions](https://doi.org/10.1214/aoap/1177005208), *Ann. Appl. Probab.* **4** (1994), 200–225, Section 2, the remark after Lemma 1 and Conjecture 1 (p. 205).
