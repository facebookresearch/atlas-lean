# delta-weakening is monotone

Consider positive Boolean formulas over real terms, as in the matrices of the formulas on the [δ-weakening](delta-weakening-and-delta-complete-decision-procedures.md) page: their atoms compare a term with zero by $t > 0$, $t \ge 0$ or $t = 0$, and they are built from atoms by conjunction and disjunction, with no negation. Fix a real value for every term. For a real $\delta$, the formula *holds with weakening $\delta$* when it holds after each atom $t > 0$ is read as $-\delta < t$, each atom $t \ge 0$ as $-\delta \le t$ and each atom $t = 0$ as $\lvert t \rvert \le \delta$; with weakening $0$ this is the unweakened formula. Then, for real numbers $\delta \le \varepsilon$, a positive formula that holds with weakening $\delta$ holds with weakening $\varepsilon$.

## Sources

- S. Gao, J. Avigad and E. M. Clarke, *δ-complete decision procedures for satisfiability over the reals*, IJCAR 2012; arXiv:1204.3513, Section 1 ("if a formula is satisfiable, its δ-weakening is always satisfiable"). The declaration also cites Definition 2.5, Lemma 2.1, Definitions 3.1–3.2 and Proposition 3.1 of the IJCAR version. <https://arxiv.org/abs/1204.3513>
