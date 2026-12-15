# Analytic functions with accumulating zeros vanish

Let $\mathbb K$ be a nontrivially normed field and $E$ a normed space over $\mathbb K$, let $U\subseteq\mathbb K$ be a preconnected set, and let $f:\mathbb K\to E$ be analytic at every point of $U$, that is, given by a convergent power series in a neighborhood of each point of $U$. If $z_0\in U$ and the zeros of $f$ accumulate at $z_0$, that is, every punctured neighborhood of $z_0$ contains a zero of $f$, then $f$ vanishes at every point of $U$.

## Sources

- Mathlib, `AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero` in `Mathlib.Analysis.Analytic.IsolatedZeros`, at the
  pinned commit <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/IsolatedZeros.lean#L210-L211>, where it is called the principle of isolated zeros, global version.
