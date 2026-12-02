# Specialization pattern near zero transport costs, conditional on convergence of varieties

In the setting of [no-entry inequalities and demand ratios at fixed transport costs](no-entry-inequalities-and-demand-ratios.md), let $\lambda^n$ ($n = 1, 2, \dots$) be transport-cost parameters with every $\lambda^n_q \in (0, 1)$ and $\lambda^n_q \to 1$ for every $q$, and let $e_n$ be a trade equilibrium at $\lambda^n$, with effective numbers $\tilde n^{k,n}$. *Assumption C (labeled; not proved here):* there is a vector $m$ with positive entries such that $\tilde n^{k,n} \to m$ for every country $k$.

**Theorem (conditional on Assumption C).**

1. *(Proposition 6, conditional.)* Suppose all populations are equal ($N^k = 1$) and Assumption 2 holds. For all sufficiently large $n$: if in $e_n$ every quality is produced in exactly one country, country $k$ produces $q$ and country $k' > k$ produces $q'$, then $q' > q$.
2. *(Footnote 37, conditional.)* Under the same hypotheses, for all sufficiently large $n$, no two countries both produce two common qualities in $e_n$.
3. *(Two countries, two qualities, conditional.)* Let $K = 2$, $Q = \{L, H\}$ and any populations, and suppose in Assumption C that $m = (\bar n_L, \bar n_H)$ is the [integrated equilibrium](integrated-equilibrium.md). If $\bar d^R_q \ne \bar d^P_q$, then for all sufficiently large $n$, quality $q$ is not produced in both countries in $e_n$.

**Proof.** Each $G^j_q$ is continuous at $m$: its integrand is continuous in $\tilde n$ and bounded by $N^j/\tilde n_q$, which is bounded near $m$ because $m_q > 0$; apply dominated convergence. With $K$ and $Q$ finite, if a statement failed for infinitely many $n$, the same countries and qualities would witness the failure along a subsequence.

(1) Suppose that along a subsequence $k$ produces $q$ and $k' > k$ produces $q' < q$. By part 2 of the fixed-cost page,

$$G^{k'}_{q'}(\tilde n^{k',n})/G^k_{q'}(\tilde n^{k,n}) \ge G^{k'}_q(\tilde n^{k',n})/G^k_q(\tilde n^{k,n}).$$

Letting $n \to \infty$ gives $G^{k'}_{q'}(m)/G^k_{q'}(m) \ge G^{k'}_q(m)/G^k_q(m)$. But the [Lemma 1 page](log-supermodular-quality-demand.md), applied at $m$ with $k' > k$ and $q > q'$, gives $G^{k'}_q(m)/G^{k'}_{q'}(m) > G^k_q(m)/G^k_{q'}(m)$, which is the strict reverse inequality.

(2) If along a subsequence $k \ne k'$ both produce $q \ne q'$, part 3 of the fixed-cost page and the limit give $G^{k'}_q(m)/G^k_q(m) = G^{k'}_{q'}(m)/G^k_{q'}(m)$. Ordering the two countries and the two qualities, this contradicts the strict inequality of Lemma 1 at $m$.

(3) If along a subsequence both countries produce $q$, part 1 of the fixed-cost page gives $G^R_q(\tilde n^{R,n}) = G^P_q(\tilde n^{P,n})$, and in the limit $G^R_q(\bar n) = G^P_q(\bar n)$, that is $\bar d^R_q = \bar d^P_q$ by (18). This contradicts the hypothesis.

## Depends on

- [No-entry inequalities and demand ratios at fixed transport costs](no-entry-inequalities-and-demand-ratios.md)
- [Richer countries demand relatively more high quality at equal variety](log-supermodular-quality-demand.md)
- [Integrated equilibrium of the two-country quality model](integrated-equilibrium.md)

## Proof depends on

- [No-entry inequalities and demand ratios at fixed transport costs](no-entry-inequalities-and-demand-ratios.md)
- [Richer countries demand relatively more high quality at equal variety](log-supermodular-quality-demand.md)
- [Dominated convergence theorem](../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section VII.B, pp. 753–754 (under the heading "Small Transport Costs": "in the limit as the vector of transport costs becomes vanishingly small, the domestic sales of each firm approach those of the integrated equilibrium"; Proposition 6; fn. 37), Appendix E.3, pp. 762–763 (the proof of Proposition 6 ends "For $\lambda \to (1, 1, \dots, 1)$ we have $\tilde n^k \to \bar n$ ..., which contradicts lemma 1"), and Section V.B, pp. 745–746 (for two countries, "only exceptionally will it happen that $\bar d^R_q = \bar d^P_q$"). **Conditional:** this page states the convergence of every country's effective varieties to a common positive limit explicitly, as the labeled Assumption C. The unconditional statements are held. Proposition 6's small-transport-cost hypothesis comes from its section heading; the page makes it a sequence $\lambda^n \to (1, \dots, 1)$. Part 3 replaces "only exceptionally" by the explicit hypothesis $\bar d^R_q \ne \bar d^P_q$. Read in the published version.
