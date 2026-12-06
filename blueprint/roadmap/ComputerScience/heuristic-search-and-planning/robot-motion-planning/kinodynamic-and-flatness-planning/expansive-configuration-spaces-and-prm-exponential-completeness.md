# Expansive configuration spaces and PRM exponential completeness

In a path-connected $(\varepsilon, \alpha, \beta)$-expansive free configuration space, a probabilistic roadmap built from $2n$ independent uniform milestones, with $n = \lceil 8\ln(8/\varepsilon\alpha\gamma)/\varepsilon\alpha + 3/\beta + 2\rceil$, is connected with probability at least $1 - \gamma$.

Let $F \subset \mathcal{C}$ be a bounded path-connected measurable free configuration space with finite positive volume $\mu(F) > 0$. For each $q \in F$, let $\mathcal{V}(q) \subseteq F$ denote the set of configurations visible from $q$ by a collision-free local-planner segment, and for any subset $M \subseteq F$ let $\mathcal{V}(M) = \bigcup_{q \in M} \mathcal{V}(q)$. For constants $\varepsilon, \alpha, \beta \in (0, 1)$, say that $F$ is **$(\varepsilon, \alpha, \beta)$-expansive** if:

1. Every point $q \in F$ sees at least an $\varepsilon$-fraction of $F$: $\mu(\mathcal{V}(q)) \ge \varepsilon\,\mu(F)$.

2. For every connected subset $S \subseteq F$, the **$\beta$-lookout**

    $$
    \operatorname{lookout}_\beta(S) = \big\{ q \in S : \mu\big(\mathcal{V}(q) \setminus S\big) \ge \beta\,\mu(F \setminus S) \big\}
    $$

    has volume at least $\mu(\operatorname{lookout}_\beta(S)) \ge \alpha\,\mu(S)$.

**Theorem (Hsu–Latombe–Motwani, 1997, Theorem 3).** Let $F$ be $(\varepsilon, \alpha, \beta)$-expansive, let $\gamma \in (0, 1)$, and set

$$
n = \left\lceil \frac{8\ln(8/\varepsilon\alpha\gamma)}{\varepsilon\alpha} + \frac{3}{\beta} + 2 \right\rceil.
$$

Let $G$ be the roadmap on $2n$ independent uniform milestones in $F$, with an edge between every mutually visible pair. Then $G$ is connected with probability at least $1 - \gamma$.

The source states Definition 1 and Theorem 3 for a free space with several path-connected components $F_j$, taking $S$ connected in each component and concluding that each component's roadmap graph is connected; the statement above is the case of one component.

## Proof route

The source's argument (Lemma 2) builds linking sequences of about $1.39/\beta$ milestones whose visibility sets each exceed $3/4$ of the free space, and bounds the probability that the $2n$ uniform milestones miss such a sequence (Hsu–Latombe–Motwani 1997).

## Depends on

- [Probabilistic completeness of the simplified probabilistic roadmap](../sampling-based-motion-planning/probabilistic-completeness-of-the-simplified-probabilistic-r.md)
- [Free configuration space](../configuration-spaces-for-motion-planning/c-free.md)

## Proof depends on

- [Probabilistic completeness of the simplified probabilistic roadmap](../sampling-based-motion-planning/probabilistic-completeness-of-the-simplified-probabilistic-r.md)
- [Free configuration space](../configuration-spaces-for-motion-planning/c-free.md)

## Sources

- D. Hsu, J.-C. Latombe, and R. Motwani, *Path Planning in Expansive Configuration Spaces*, Proceedings of the 1997 IEEE International Conference on Robotics and Automation (ICRA), 2719–2726, [doi:10.1109/robot.1997.619371](https://doi.org/10.1109/robot.1997.619371), Definition 1, Lemma 2 and Theorem 3.
- L. E. Kavraki, P. Švestka, J.-C. Latombe, and M. H. Overmars, *Probabilistic Roadmaps for Path Planning in High-Dimensional Configuration Spaces*, IEEE Transactions on Robotics and Automation 12(4) (1996), 566–580, [doi:10.1109/70.508439](https://doi.org/10.1109/70.508439), probabilistic roadmaps for high-dimensional configuration spaces.
- S. M. LaValle, *Planning Algorithms*, Cambridge University Press, 2006, [doi:10.1017/CBO9780511546877](https://doi.org/10.1017/CBO9780511546877), Chapter 5 (Sampling-Based Motion Planning), expansive spaces and PRM analysis.
