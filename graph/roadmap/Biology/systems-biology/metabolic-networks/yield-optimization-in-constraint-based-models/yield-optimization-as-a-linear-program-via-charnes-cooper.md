# Substrate uptake at yield-optimal and rate-optimal states

Let $P = \{ x \in \mathbb{R}^n : A x \le b \}$ be a nonempty flux polyhedron (steady state $Sx = 0$, irreversibilities and any further linear constraints such as uptake bounds, written as inequalities) and let $c, d \in \mathbb{R}^n$. The **yield**

$$Y(x) = \frac{c^{\mathsf T} x}{d^{\mathsf T} x}$$

is defined on $D = \{ x : d^{\mathsf T} x > 0 \}$; typically $c$ weights product fluxes and $d$ substrate uptake fluxes. **Yield optimization** is the linear-fractional program (LFP)

$$\max_{x \in P_{>}} Y(x), \qquad P_{>} = \{ x \in P : d^{\mathsf T} x > 0 \},$$

in contrast to rate optimization $\max_{x \in P} c^{\mathsf T} x$ (flux balance analysis).

A **rate-optimal** solution is a maximizer $x^*_r$ of $c^{\mathsf T}x$ over $P$, and a **yield-optimal** solution is a maximizer $x^*_y$ of $Y$ over $P_{>}$. If $c^{\mathsf T}x^*_r \ge c^{\mathsf T}x^*_y > 0$ and $Y(x^*_y) \ge Y(x^*_r) > 0$, then $d^{\mathsf T}x^*_r \ge d^{\mathsf T}x^*_y$: the substrate uptake in yield-optimal states is never larger than the substrate uptake in rate-optimal states.

## Depends on

- [Optimal value of flux balance analysis](../../stochastic-reaction-networks-and-simulation/stochastic-mass-action-metabolic-control-and-flu/fba-value.md)

## Remarks

**The source's version.** Klamt, Müller, Regensburger and Zanghellini (2018), Section 2.2.1, after Equation (12): "We note that, given rate- and yield-optimal solutions, … and …, respectively, the inequalities … and … imply …. In biological terms, the substrate uptake in yield-optimal states is never larger than the substrate uptake in rate-optimal states." (formulas elided; stated below): $x^*_r$, $x^*_y$, $c^{\mathsf T}x^*_r \ge c^{\mathsf T}x^*_y > 0$, $Y(x^*_y) \ge Y(x^*_r) > 0$ and $d^{\mathsf T}x^*_r \ge d^{\mathsf T}x^*_y$.

## Related topics

- [Yield Optimization charnes Cooper](yield-optimization-charnes-cooper.md)

## Sources

- S. Klamt, S. Müller, G. Regensburger and J. Zanghellini, "A mathematical framework for yield (vs. rate) optimization in constraint-based modeling and applications in metabolic engineering", Metabolic Engineering (2018), Section 2.2, Eq. (5), and Section 2.2.1, Eqs. (7)–(12) and the paragraph after Eq. (12), <https://doi.org/10.1016/j.ymben.2018.02.001>, PMCID PMC5992331.
