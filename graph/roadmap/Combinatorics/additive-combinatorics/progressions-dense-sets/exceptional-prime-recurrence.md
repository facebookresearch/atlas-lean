# The weighted recurrence over exceptional prime sets

Let $Y(n,A)$ and its maximum $\mathcal Y(n)$ be as in [The signed square-difference functional](signed-square-difference-functional.md), with $d$, $\tau$, $\sigma_0$ and the exceptional masses $\eta_p$ as there. Let $M_0$ be as in [Positive proportion of good cycle residues](good-square-residue-assignments.md), and let $\rho$ be the probability that the uniform residue assignment there is good, as in the claimed preprint. For $J\subseteq\mathcal P_N$ put $q_J=\prod_{p\in J}p$, $\eta_J=\prod_{p\in J}\eta_p$ and $n_J=\lceil N/(M_0q_J)^2\rceil$, as defined in the claimed preprint; empty products have value $1$, so $q_\varnothing=\eta_\varnothing=1$ and $n_\varnothing=\lceil N/M_0^2\rceil$.

There are absolute constants $K\lt \infty$ and $N_1\ge2$ such that, for every integer $N\ge N_1$,

$$
\mathcal Y(N)\le KN^{-\sigma_0}+(1+u_N)\Bigl((1-\rho)\,\mathcal Y(n_\varnothing)+\rho\sum_{\varnothing\ne J\subseteq\mathcal P_N,\ q_J\le N^\tau}\eta_J\,\mathcal Y(n_J)\Bigr),\qquad u_N=(1+M_0^2N^{2\tau-1})^d-1.
$$

In particular, $u_N\to0$ as $N\to\infty$. The constants $K$ and $N_1$ do not depend on any proposed induction bound for $\mathcal Y$.

This step follows the argument of a 2026 unrefereed preprint.

## Depends on

- [The signed square-difference functional](signed-square-difference-functional.md)
- [Positive proportion of good cycle residues](good-square-residue-assignments.md)

## Proof depends on

- [Transfer to a shorter square-step interval](square-step-transfer.md)
- [Cancellation on good residue assignments](good-residue-square-contraction.md)
- Uniform moments of the signed lifts for the large-product tail (Lemma 5.2).

## Sources

- OpenAI, [“A power saving for square-difference-free sets”](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-power-saving-for-square-difference-free-sets-September-24-2026/paper.pdf#page=44), September 24, 2026, Proposition 9.1, (9.3)–(9.12) (pp. 44–45), and the induction in Theorem 9.2 (pp. 46–47).
- [Formal development's form of the induction step, with one prime family fixed at every length](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/InductiveBounds.lean#L27-L42).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
