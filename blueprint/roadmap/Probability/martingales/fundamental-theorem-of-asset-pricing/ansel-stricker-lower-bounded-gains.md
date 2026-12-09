# Lower-bounded gains from a local martingale (Ansel–Stricker)

Let $S$ be a càdlàg $\mathbb R^d$-valued local martingale on a finite time interval $[0,T]$ on a filtered probability space satisfying the usual conditions. Let $H$ be a predictable $S$-integrable portfolio and let $G=H\cdot S$ be its gain process starting at zero, with the integral understood in the vector sense. Suppose there is a deterministic constant $a\ge 0$ such that almost surely $G_t\ge -a$ for every $t\in[0,T]$. Then $G$ is a local martingale. In particular, $G$ is a supermartingale: $G+a$ is a nonnegative local martingale.

## Depends on

- [Local martingales and localization](../quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Stochastic integral against a semimartingale](../../stochastic-calculus/it-s-formula/semimartingales-with-jumps/stochastic-integral-against-a-semimartingale.md)

## Expansion

State and link the martingale-limit criterion of De Donno and Pratelli, Theorem 1. Their proof uses martingales obtained by truncating the portfolio and localizing. Convergence uniformly in probability is not the only input: the criterion also controls the positive and negative parts of the jumps of the approximants and requires local integrable lower bounds for the limit.

## Sources

- M. De Donno and M. Pratelli, [“On a lemma by Ansel and Stricker”](http://www.dm.unipi.it/~pratelli/research/AS-lemma.pdf), *Séminaire de Probabilités XL*, Lecture Notes in Mathematics 1899 (2007), 411–414, Theorem 1 and Corollary 2.
- J. Teichmann, [*Mathematical Finance*](https://metaphor.ethz.ch/x/2019/hs/401-4889-00L/src/lecturenotesMF20180108.pdf), Chapter 1, Lemma 4.7 and its application in the proof of Lemma 4.6 under a local martingale measure.
