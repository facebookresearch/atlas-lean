# Substrate uptake at yield-optimal and rate-optimal states

Let $m, n \in \mathbb N$, $A \in \mathbb{R}^{m\times n}$ and $b \in \mathbb{R}^m$, let $P = \{ x \in \mathbb{R}^n : A x \le b \}$ be nonempty, and let $c, d \in \mathbb{R}^n$. Write $P_{>} = \{ x \in P : d^{\mathsf T} x > 0 \}$ and, for $x$ with $d^{\mathsf T}x > 0$, let the **yield** be

$$Y(x) = \frac{c^{\mathsf T} x}{d^{\mathsf T} x}.$$

Let $x^*_r, x^*_y \in P$ with $d^{\mathsf T}x^*_r > 0$ and $d^{\mathsf T}x^*_y > 0$, where $x^*_r$ is **rate-optimal**, a maximizer of $c^{\mathsf T}x$ over $P$, and $x^*_y$ is **yield-optimal**, a maximizer of $Y$ over $P_{>}$. If $c^{\mathsf T}x^*_r \ge c^{\mathsf T}x^*_y > 0$ and $Y(x^*_y) \ge Y(x^*_r) > 0$, then $d^{\mathsf T}x^*_r \ge d^{\mathsf T}x^*_y$.

## Remarks

The source's claims beyond the statement above. In constraint-based models of metabolism, the polyhedron $P$ collects the steady-state condition $Sx = 0$, the irreversibilities and further linear constraints such as uptake bounds, written as inequalities; $c$ typically weights product fluxes and $d$ substrate uptake fluxes. Yield optimization, maximizing $Y$ over $P_{>}$, is a linear-fractional program, in contrast to rate optimization, maximizing $c^{\mathsf T}x$ over $P$ (flux balance analysis). In biological terms the inequality says that the substrate uptake in yield-optimal states is never larger than in rate-optimal states (Klamt, Müller, Regensburger and Zanghellini, 2018, Section 2.2, Eq. (5), and Section 2.2.1, Eqs. (7)–(12) and the paragraph after Eq. (12)).

## Related topics

- [Yield Optimization charnes Cooper](yield-optimization-charnes-cooper.md)

## Sources

- S. Klamt, S. Müller, G. Regensburger and J. Zanghellini, "A mathematical framework for yield (vs. rate) optimization in constraint-based modeling and applications in metabolic engineering", Metabolic Engineering (2018), Section 2.2, Eq. (5), and Section 2.2.1, Eqs. (7)–(12) and the paragraph after Eq. (12), <https://doi.org/10.1016/j.ymben.2018.02.001>, PMCID PMC5992331.
