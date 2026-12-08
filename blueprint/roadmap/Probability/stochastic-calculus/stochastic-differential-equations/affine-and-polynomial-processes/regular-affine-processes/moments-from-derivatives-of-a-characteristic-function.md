# Moments of a finite measure from derivatives of its characteristic function

Let $N \ge 1$, let $\nu$ be a finite Borel measure on $\mathbb{R}^N$, and let $g(y) = \int_{\mathbb{R}^N}e^{i\langle y, x\rangle}\,\nu(dx)$ for $y \in \mathbb{R}^N$ be its characteristic
function, with $\langle y, x\rangle = \sum_ky_kx_k$.

1. Let $k \ge 1$ and $1 \le j \le N$. If the partial derivative $(\partial_{y_j})^{2k}g(0)$ exists, then $\int_{\mathbb{R}^N}x_j^{2k}\,\nu(dx) < \infty$.
2. Let $k \ge 1$. If $\int_{\mathbb{R}^N}|x|^k\,\nu(dx) < \infty$, then $g$ is $k$ times continuously differentiable on $\mathbb{R}^N$ and, for $1 \le l \le k$ and
   $1 \le j_1, \dots, j_l \le N$,

$$
\partial_{y_{j_1}}\cdots\partial_{y_{j_l}}g(y) = i^l\int_{\mathbb{R}^N}x_{j_1}\cdots x_{j_l}\,e^{i\langle y, x\rangle}\,\nu(dx)\qquad\text{for all } y \in \mathbb{R}^N .
$$

## Depends on

None.

## Proof depends on

None among the pages here.

## Proof outline

The source proves item 1 by passing to the marginal $\nu_j = \nu \circ (x \mapsto x_j)^{-1}$ on $\mathbb{R}$, whose characteristic function is $s \mapsto g(se_j)$, so that
$(\partial_s)^{2k}g(se_j)|_{s=0} = (\partial_{y_j})^{2k}g(0)$, and applying the one-dimensional result (Lukacs, *Characteristic Functions*, 2nd ed., 1970, Theorem 2.3.1): if the
characteristic function of a finite measure on $\mathbb{R}$ has a derivative of order $2k$ at $0$, the measure has a finite moment of order $2k$. That one-dimensional result is not linked from this
page; a proof must establish it (by induction on $k$, from the second symmetric difference quotient and Fatou's lemma) or link it. Item 2 is differentiation under
the integral sign: the derivatives of $y \mapsto e^{i\langle y, x\rangle}$ of order $l \le k$ are bounded by $|x|^l \le 1 + |x|^k$, which is $\nu$-integrable, and continuity of the derivatives
follows by dominated convergence.

## Expansion

- Add planned pages for the intermediate proof steps noted in the proof outline or proof notes above, and link them under `## Proof depends on`.

## Sources

- D. Duffie, D. Filipović and W. Schachermayer, "Affine processes and applications in finance", *Annals of Applied Probability* 13(3):984–1053, 2003, <https://doi.org/10.1214/aoap/1060202833>, Appendix, Lemma A.1 and its proof. Read in the publisher's open-access copy (Project Euclid).
