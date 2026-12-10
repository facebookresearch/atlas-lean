
# The market surplus falls up the wage ladder

With the [urn-ball probabilities](urn-ball-hiring-and-employment-probabilities.md) $q$ and $f$, let $C, S > 0$, let $\bar a$ be the maximal queue length, and let $0 < a_1 < a_2 < \dots < a_M \le \bar a$ be the queue lengths on the rungs of a wage ladder. The *market surplus* of an applicant on rung $i - 1$, who applies to rung $i$, is

$$E_{i-1} = \frac{C\, q(a_i)}{f(a_i)}, \qquad i = 1, \dots, M,$$

as in the [rung conditions](the-rung-conditions-determine-the-ladder-from-the-top.md). Then

$$E_0 > E_1 > \dots > E_{M-1} \ge S,$$

so every applicant below the top rung is willing to pay the application cost, and the market surplus is strictly smaller for applicants on higher rungs.

## Depends on

- [Urn-ball hiring and employment probabilities](urn-ball-hiring-and-employment-probabilities.md)

## Proof depends on

- [Properties of the urn-ball probabilities](properties-of-the-urn-ball-probabilities.md): parts 5 and 6, which give $E_{i-1} = C/(e^{a_i} - 1 - a_i)$, strictly decreasing in $a_i$, and $E_{i-1} \ge S$ exactly when $a_i \le \bar a$.

Since the $a_i$ strictly increase with $i$, part 5 gives $E_{i-2} > E_{i-1}$ for $2 \le i \le M$. Since $a_M \le \bar a$, part 6 gives $E_{M-1} \ge S$.

## Sources
- A. Delacroix and S. Shi, "Directed search on the job and the wage ladder", *International Economic Review* 47(2):651–699, 2006, <https://doi.org/10.1111/j.1468-2354.2006.00392.x> (version read: the typeset journal article): Section 6.1, Proposition 5(i), and its proof in Appendix F. The source derives the increasing queue lengths from its Proposition 2 and $a_M \le \bar a$ from (24); this page takes both as hypotheses. Proposition 5(ii), that the wage gaps shrink up the ladder, needs the source's condition (40) and is not stated here.
