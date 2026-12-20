# An integer cutoff for the Graeffe iteration budget

Let $n\ge2$ be an integer, let $N(n)$ be the Graeffe iteration budget for degree $n$, and let $q\ge0$ be an integer. Then

$$N(n)\le q+5\quad\Longleftrightarrow\quad n\le 2^{2^q-1}.$$

In particular, $N(n)-5$ is the least nonnegative integer $q$ for which the right-hand inequality holds.

## Depends on

- [The Graeffe iteration budget](graeffe-iteration-budget.md)

## Proof depends on

- [The Graeffe iteration budget](graeffe-iteration-budget.md) — unfold the budget and use that, for integer $q$, $\lceil x\rceil\le q$ is equivalent to $x\le q$. Exponentiating base two changes $\log_2(1+\log_2 n)\le q$ to $1+\log_2 n\le 2^q$. Subtract one and exponentiate again. Both exponentiations preserve and reflect the weak inequality.

## Remarks

This is an integer reformulation of equation (6) in the cited arXiv preprint (version 4).

## Sources

- R. Becker, M. Sagraloff, V. Sharma, and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4), 2016, §2, p. 10 (binary logarithm), and §3.2, Lemma 1, equation (6), p. 14.
