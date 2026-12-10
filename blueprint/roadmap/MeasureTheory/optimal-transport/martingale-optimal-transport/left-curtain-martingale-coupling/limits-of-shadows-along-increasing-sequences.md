# Limits of shadows along increasing sequences

In the notation of the [shadow](the-shadow-of-a-measure.md), let $(\mu_n)$ be increasing in the convex order with $\mu_n \preceq_C \mu \preceq_E \nu$ for all $n$. Then $(\mu_n)$ and $(S^\nu(\mu_n))$ converge in $\mathcal M$, and the limit of the shadows is the shadow of the limit: $\lim_n S^\nu(\mu_n) = S^\nu(\lim_n \mu_n)$.

## Depends on

- [The shadow of a measure](the-shadow-of-a-measure.md)

## Proof depends on

- [Potential functions of measures with finite first moment](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/potential-functions-of-measures.md)
- [Convex order, measure order and convergence through potential functions](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/convex-order-through-potential-functions.md)
- [The shadow of a measure](the-shadow-of-a-measure.md)

## Proof

All measures below have the mass $k$ and barycenter $m$ of $\mu$. By part 1 of the [potential-function criteria](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/convex-order-through-potential-functions.md), $u_{\mu_0} \le u_{\mu_1} \le \dots \le u_\mu$, so $u_\infty = \lim_n u_{\mu_n}$ exists, is convex, and lies between $u_{\mu_0}$ and $u_\mu$, both asymptotic to $k|x - m|$. By [the potential-function proposition](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/potential-functions-of-measures.md), $u_\infty = u_{\mu_\infty}$ for some $\mu_\infty \in \mathcal M$, and the family $(\mu_n)$ is uniformly integrable: for $c \ge 0$, $|y|\,1_{\{|y| \ge c\}} \le (2|y| - c)^+$, a convex function, so $\int_{\{|y| \ge c\}} |y|\,d\mu_n \le \int (2|y| - c)^+\,d\mu \to 0$ uniformly in $n$. So by part 3 of the criteria $\mu_n \to \mu_\infty$ in $\mathcal M$; also $\mu_n \preceq_C \mu_\infty \preceq_C \mu \preceq_E \nu$.

Let $F_n$ be the set of $\eta$ with $\mu_n \preceq_C \eta \le \nu$. Since $(\mu_n)$ increases, $F_{n+1} \subseteq F_n$, and $S^\nu(\mu) \in F_n$ because $\mu_n \preceq_C \mu \preceq_C S^\nu(\mu)$. By minimality of [shadows](the-shadow-of-a-measure.md), $S^\nu(\mu_n) \preceq_C S^\nu(\mu_{n+1}) \preceq_C S^\nu(\mu)$, so as above, with $S^\nu(\mu)$ in place of $\mu$ in the uniform integrability bound, $S^\nu(\mu_n) \to S_\infty$ in $\mathcal M$, with $u_{S^\nu(\mu_n)} \uparrow u_{S_\infty}$.

Since $\mu_n \preceq_C \mu_\infty \preceq_C S^\nu(\mu_\infty) \le \nu$, minimality gives $S^\nu(\mu_n) \preceq_C S^\nu(\mu_\infty)$, so $u_{S_\infty} \le u_{S^\nu(\mu_\infty)}$ and $S_\infty \preceq_C S^\nu(\mu_\infty)$. Conversely, $u_{\mu_n} \le u_{S^\nu(\mu_n)}$ gives $u_{\mu_\infty} \le u_{S_\infty}$, that is, $\mu_\infty \preceq_C S_\infty$; and $u_\nu - u_{S^\nu(\mu_n)}$ is convex by part 2 of the criteria, so its pointwise limit $u_\nu - u_{S_\infty}$ is convex and $S_\infty \le \nu$. So $S_\infty$ is a candidate for the shadow of $\mu_\infty$, and $S^\nu(\mu_\infty) \preceq_C S_\infty$. The two inequalities give $u_{S_\infty} = u_{S^\nu(\mu_\infty)}$, hence $S_\infty = S^\nu(\mu_\infty)$ by the uniqueness in the potential-function proposition.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 4.3, Proposition 4.15 and its proof.
- F. Hirsch and B. Roynette, "A new proof of Kellerer's theorem", *ESAIM: Probability and Statistics* 16:48–60, 2012, <https://doi.org/10.1051/ps/2011164>: Section 2.2, the proof of Proposition 2.5 (1), for the uniform integrability bound.
