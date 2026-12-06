# Expansive configuration spaces and PRM exponential completeness

In a path-connected $(\varepsilon, \alpha, \beta)$-expansive free configuration space $F$, a probabilistic roadmap (PRM) built from $n$ independent uniform milestones connects every valid query with failure probability decaying exponentially in $n$, scaling logarithmically in $1/\gamma$ and inversely in $(\varepsilon\alpha, \beta)$.

Let $F \subset \mathcal{C}$ be a bounded path-connected measurable free configuration space with finite positive volume $\mu(F) > 0$. For each $q \in F$, let $\mathcal{V}(q) \subseteq F$ denote the set of configurations visible from $q$ by a collision-free local-planner segment, and for any subset $M \subseteq F$ let $\mathcal{V}(M) = \bigcup_{q \in M} \mathcal{V}(q)$. For constants $\varepsilon, \alpha, \beta \in (0, 1]$, say that $F$ is **$(\varepsilon, \alpha, \beta)$-expansive** if:

1. Every point $q \in F$ sees at least an $\varepsilon$-fraction of $F$: $\mu(\mathcal{V}(q)) \ge \varepsilon\,\mu(F)$.

2. For every nonempty subset $M \subseteq F$ with visibility union $S = \mathcal{V}(M) \subseteq F$, the **$\beta$-lookout**

    $$
    \operatorname{lookout}_\beta(S) = \big\{ q \in S : \mu\big(\mathcal{V}(q) \setminus S\big) \ge \beta\,\mu(F \setminus S) \big\}
    $$

    has volume at least $\mu(\operatorname{lookout}_\beta(S)) \ge \alpha\,\mu(S)$.

**Theorem (Hsu–Latombe–Motwani, 1997).** Let $F$ be $(\varepsilon, \alpha, \beta)$-expansive and let $G_n$ be the PRM constructed from $n$ i.i.d. uniform samples in $F$ connecting every mutually visible pair. For any failure tolerance $\gamma \in (0, 1)$, there exists a sample threshold

$$
n = O\!\left(\frac{1}{\varepsilon\alpha}\log\frac{1}{\varepsilon\alpha\gamma} + \frac{1}{\beta}\log\frac{1}{\gamma}\right)
$$

beyond which, with probability at least $1 - \gamma$, $G_n$ contains a single connected roadmap component whose visibility union covers $F$ (so every valid query in $F$ succeeds with failure probability decaying exponentially in $n$).

## Proof route

Split the $n$ i.i.d. samples into linking-sequence milestones and coverage milestones. Start from any milestone $q_1 \in F$ (whose visibility set $S_1 = \mathcal{V}(q_1)$ covers at least $\varepsilon\,\mu(F)$). Inductively, while $S_j = \mathcal{V}(\{q_1, \dots, q_j\}) \subsetneq F$, the lookout condition guarantees that each fresh uniform sample lands in $\operatorname{lookout}_\beta(S_j)$ with probability at least $\alpha\,\mu(S_j)/\mu(F) \ge \varepsilon\alpha$, and once such a lookout point is added, the remaining uncovered fraction shrinks by a factor of at most $1 - \beta$ (requiring $O(\beta^{-1}\log(1/\gamma))$ steps to cover the component). Applying standard Chernoff and union bounds over the linking sequence yields exponential decay of failure probability and the stated asymptotic sample complexity (Hsu–Latombe–Motwani 1997).

## Depends on

- [Probabilistic completeness of the simplified probabilistic roadmap](../sampling-based-motion-planning/probabilistic-completeness-of-the-simplified-probabilistic-r.md)
- [Free configuration space](../configuration-spaces-for-motion-planning/c-free.md)

## Proof depends on

- [Probabilistic completeness of the simplified probabilistic roadmap](../sampling-based-motion-planning/probabilistic-completeness-of-the-simplified-probabilistic-r.md)
- [Free configuration space](../configuration-spaces-for-motion-planning/c-free.md)

## Sources

- D. Hsu, J.-C. Latombe, and R. Motwani, *Path Planning in Expansive Configuration Spaces*, Proceedings of the 1997 IEEE International Conference on Robotics and Automation (ICRA), 2719–2726, [doi:10.1109/robot.1997.619371](https://doi.org/10.1109/robot.1997.619371), expansive configuration spaces and exponential PRM completeness.
- L. E. Kavraki, P. Švestka, J.-C. Latombe, and M. H. Overmars, *Probabilistic Roadmaps for Path Planning in High-Dimensional Configuration Spaces*, IEEE Transactions on Robotics and Automation 12(4) (1996), 566–580, [doi:10.1109/70.508439](https://doi.org/10.1109/70.508439), probabilistic roadmaps for high-dimensional configuration spaces.
- S. M. LaValle, *Planning Algorithms*, Cambridge University Press, 2006, [doi:10.1017/CBO9780511546877](https://doi.org/10.1017/CBO9780511546877), Chapter 5 (Sampling-Based Motion Planning), expansive spaces and PRM analysis.
