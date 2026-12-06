# Conjecture: sharp logarithmic alignment coefficient

In the i.i.d. local alignment model, let $M_n$ be the optimal local score on two words of length $n$, and consider any penalties $(\mu,\delta)\in[0,\infty]^2$ in the negative phase $a(\mu,\delta)<0$. Let $b$ be the coefficient parameter in equation (8) of Arratia and Waterman, with forbidden moves treated as in the infinite-penalty model.

The authors' Conjecture 2 is that $M_n/\log n$ converges in probability to $2b$. Lemma 2 gives an interval from $b$ to $2b$, up to slack, not convergence to either endpoint in the full model. The paper cites their 1989 result for the special case with deletions forbidden.

## Depends on

- [I.i.d. letters from index 1](../iidletters.md)
- [Local score](local-score.md)
- [Growth constant](growth-const.md)
- [Logarithmic coefficient](log-coeff.md)
- [Local alignment with infinite penalties](infinite-penalties-for-local-alignment.md)

## Expansion

Preserve the distinction between the established upper bound and the conjectured matching lower bound. The independent-block argument in Lemma 2 loses a factor of two; a general resolution must handle the dependence between overlapping candidate windows or supply another lower-bound argument.

## Sources

- R. Arratia and M. S. Waterman, [A phase transition for the score in matching random sequences allowing deletions](https://doi.org/10.1214/aoap/1177005208), *Ann. Appl. Probab.* **4** (1994), 200–225, Section 2, equations (8)–(9), Conjecture 2 and Lemma 2 (p. 206).
