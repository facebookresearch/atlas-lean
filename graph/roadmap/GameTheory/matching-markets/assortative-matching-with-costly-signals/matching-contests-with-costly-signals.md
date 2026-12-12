# Matching contests with costly signals

There are $n$ men and $k$ women with $n \ge k \ge 1$; the source writes the women as $\{1, \dots, k\}$ with $n \ge k$. Each man has a private attribute $x$ and each woman a private attribute $y$, drawn independently from distributions $F$ on $[0, \tau_F]$ and $G$ on $[0, \tau_G]$ ($\tau_F, \tau_G \le \infty$). The source assumes $F(0) = G(0) = 0$, continuous densities $f > 0$ and $g > 0$, and finite first and second moments. A man with attribute $x$ matched to a woman with attribute $y$ gets $xy$, and so does she.

In the *matching contest* every agent simultaneously sends a signal $b \ge 0$. Agents on each side are ranked by their signals and matched assortatively: the man with the highest signal is matched with the woman with the highest signal, the second highest with the second highest, and so on, so the $n - k$ men with the lowest signals stay unmatched. Ties are broken at random. A man with attribute $x$ who sends $b$ and is matched to a woman with attribute $y$ gets net utility $xy - b$, and $-b$ if unmatched; women's payoffs are symmetric. A *symmetric strictly separating equilibrium* is a Bayesian equilibrium in which all men use one strictly increasing, differentiable signalling function $\beta$ of their attribute and all women one strictly increasing, differentiable function $\gamma$.

## Expansion

Statement prerequisites:

None: the model uses only finite sets, distributions on intervals and expected payoffs.

Proof prerequisites:

None: a definition has no proof.

## Sources

- Heidrun C. Hoppe, Benny Moldovanu and Aner Sela, "The theory of assortative matching based on costly signals", Review of Economic Studies 76 (2009), 253–281, Section 2 and the opening of Section 3.1, whose maximization problem gives an unmatched agent $-b$. <https://doi.org/10.1111/j.1467-937X.2008.00517.x>
