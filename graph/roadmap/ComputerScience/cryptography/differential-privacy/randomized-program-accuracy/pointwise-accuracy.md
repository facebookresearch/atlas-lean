# Accuracy at an input for a fixed tolerance triple

Let $P$ be a randomized program on inputs $\mathcal U$ with [output law](output-law.md) on $\mathcal V$, and let $f=\det(P):\mathcal U\to\mathcal V$ be the deterministic function it approximates. Use an input distance $d$ as in [distance to disagreement](distance-to-disagreement.md). For each input $u$, let $d'_u$ be a distance on $\mathcal V$ in the same sense: nonnegative, symmetric, zero on the diagonal, and possibly infinite. Write $B(v,u,\gamma)=\{v'\in\mathcal V:d'_u(v,v')\le\gamma\}$ for the output ball.

For $\alpha,\gamma\in\mathbb R_{\ge 0}$ and $\beta\in[0,1]$, the program is *$(\alpha,\beta,\gamma)$-accurate at $u$* if

$$
\mathrm{dd}_{f,d}(u)>\alpha\quad\Longrightarrow\quad
\Pr\bigl(P(u)\in B(f(u),u,\gamma)\bigr)\ge 1-\beta.
$$

Here the probability is that of the indicated measurable output event. The program is *$(\alpha,\beta,\gamma)$-accurate* if it is accurate for this same triple at every input.

## Depends on

- [Output law of a randomized program](output-law.md)
- [Distance to disagreement](distance-to-disagreement.md)

## Proof depends on

## Sources

- G. Barthe, R. Chadha, P. Krogmeier, A. P. Sistla and M. Viswanathan, [“Deciding Accuracy of Differential Privacy Schemes”](https://doi.org/10.1145/3434289), POPL 2021, §2, output balls and Definition 2 ([arXiv:2011.06404v1](https://arxiv.org/abs/2011.06404v1)).
