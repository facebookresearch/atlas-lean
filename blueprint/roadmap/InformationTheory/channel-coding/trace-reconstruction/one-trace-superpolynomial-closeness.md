# The one-trace closeness question for trace reconstruction

Fix $q\in(0,1)$. For a word $x\in\{0,1\}^n$ let $\Delta x$ be the law of the trace of $x$, obtained by deleting each bit of $x$ independently with probability $q$ and concatenating the remaining bits; it is a probability measure on the words of length at most $n$. For $n\ge1$ let $d_n$ be the least total variation distance $d_{\mathrm{TV}}(\Delta x,\Delta y)$ over pairs of distinct words $x,y\in\{0,1\}^n$.

The *one-trace closeness question* asks whether $n^Cd_n\to0$ as $n\to\infty$ for every $C>0$.

## Remarks

**The source's formulation.** Holden and Lyons: "Our main question is the following: How many traces are needed to reconstruct $x$ with high probability? A closely related question is, given strings $x$ and $y$, how many traces are needed to determine whether the input string was $x$ or $y$." (Section 1), and "In general, the number of samples required to distinguish two probability measures is related to, but not determined by, the total variation distance between those measures" (Section 1). They write $\Delta x$ for "the law of the trace we obtain when applying the deletion channel with deletion probability $q$ to $x$". The page states the closely related question for the total variation distance of single traces.

**Known bounds.** For two explicit words $x_n\ne y_n$, Holden and Lyons prove: "For all $q \in (0,1)$, there is a constant $C > 0$ such that for all $n \ge 1$, the total variation distance $d_{\mathrm{TV}}(\Delta x_n, \Delta y_n)$ between $\Delta x_n$ and $\Delta y_n$ satisfies $C^{-1}n^{-3/4}(\log n)^{-1/2} \le d_{\mathrm{TV}}(\Delta x_n, \Delta y_n) \le Cn^{-3/4}$." (Proposition 1.4).

## Depends on

- [Binary deletion experiment and trace sample budgets](deletion-experiment.md)

## Related topics

- [The polynomial-sample question for trace reconstruction](superpolynomial-sample-complexity.md)
- [The superpolynomial-sample question with varying deletion probability](varying-noise-sample-lower-bound.md)

## Sources

- Nina Holden, Russell Lyons, "Lower bounds for trace reconstruction", *Annals of Applied Probability* 30(2) (2020), 503–525, <https://doi.org/10.1214/19-AAP1506>, with its erratum, which corrects the proof of Lemma 3.1, <https://doi.org/10.1214/22-AAP1827>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1808.02336v2.
- Nina Holden, Russell Lyons, "Lower bounds for trace reconstruction", preprint arXiv:1808.02336v2 (2019), Section 1 and Proposition 1.4, <https://arxiv.org/abs/1808.02336>.
