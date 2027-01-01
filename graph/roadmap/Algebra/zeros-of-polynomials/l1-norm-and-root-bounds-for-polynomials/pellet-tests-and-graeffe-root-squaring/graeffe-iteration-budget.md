# The Graeffe iteration budget

For each integer degree $n\ge2$, define the iteration budget $N(n)$ to be the integer

$$N(n)=\left\lceil\log_2(1+\log_2 n)\right\rceil+5.$$

Here $\log_2$ is the ordinary real logarithm to base two, and $\lceil x\rceil$ is the least integer greater than or equal to the real number $x$. The ceiling applies to the outer logarithm; the inner logarithm is not rounded. Since $n\ge2$, the budget is at least six. It counts applications of the Graeffe transform, with the starting polynomial at step zero.

## Remarks

The cited text is the arXiv preprint (version 4).

## Sources

- R. Becker, M. Sagraloff, V. Sharma, and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4), 2016, equation (1), p. 4 (degree range); §2, p. 10 (binary logarithm); §3.2, Lemma 1, equation (6), p. 14, and Algorithm 2, p. 15 (iteration budget).
