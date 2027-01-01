# Avin-Shpitser-Pearl: path-specific effects are identifiable iff there is no recanting witness

A path-specific causal effect is identifiable from experiments in a Markovian model exactly when no recanting witness exists: no variable that transmits the active treatment along one path to the outcome and the reference treatment along another.

**Theorem (Avin–Shpitser–Pearl).** Let $G$ be a DAG of a Markovian causal model with finite value sets of at least two elements and positive experimental distributions, $X$ a treatment with active and reference values $x\neq x^\ast$, and $Y$ an outcome. Let the effect subgraph $g$ be a set of edges of $G$, and let $\bar g=G\setminus g$, which may be assumed to consist of edges on directed paths from $X$ to $Y$. For each vertex $V$, split its parents into $\operatorname{pa}_g(V)$, joined to $V$ by edges of $g$, and $\operatorname{pa}_{\bar g}(V)$. The modified model $M_g$ replaces each mechanism $f_V$ by

$$
f^g_V(\operatorname{pa}_g(V),u)=f_V\big(\operatorname{pa}_g(V),\operatorname{pa}_{\bar g}(V)^\ast,u\big),
$$

where $\operatorname{pa}_{\bar g}(V)^\ast$ are the values of those parents under $\mathrm{do}(X=x^\ast)$ in the original model, and the $g$-specific effect is the total effect $P(Y_x)$ in $M_g$ compared with $P(Y_{x^\ast})$. In particular, a vertex $W$ may feed its value in $M_g$ under $\mathrm{do}(X=x)$ along edges of $g$ and its value in the original model under $\mathrm{do}(X=x^\ast)$ along edges of $\bar g$, and these two copies need not agree. The first copy need not be the ordinary counterfactual $W_x$ either, since directed paths from $X$ to $W$ can use edges of $\bar g$. A recanting witness is a vertex $W\neq X$ such that there is a directed path in $g$ from $X$ to $W$, a directed path in $g$ from $W$ to $Y$, and a directed path from $W$ to $Y$ in $G$ that is not contained in $g$. Then: (1) if there is a recanting witness, the $g$-specific effect is not identifiable from the set of all experimental distributions over the class of finite discrete Markovian models with graph $G$ (whose value sets are not fixed in advance); (2) if there is no recanting witness, it is identifiable. In case (2), repeated application of the source's two effect-preserving rules moves every edge of $\bar g$ to an edge out of $X$. Let $\alpha$ be the edges out of $X$ that remain in the resulting subgraph. Then

$$
P\big(Y_x\text{ in }M_g=y\big)=\sum_{v\,:\,v_Y=y}\ \prod_{V\neq X}P\big(v_V\mid\operatorname{pa}(V)\big)\Big|_{X\text{-entry}=x\text{ if }(X\to V)\in\alpha,\ x^\ast\text{ otherwise}},
$$

the sum running over values of all variables other than $X$, with non-treatment parents at their summed values. In this treatment-edge form, every variable takes a single mixed-world value. For example, with $X\to A\to W\to Y$ and $X\to B\to W\to Y$ and only $X\to B$ removed from $g$, $W$ combines $A$ under $x$ and $B$ under $x^\ast$.

## Expansion

For (1), the two copies of a witness $W$, its value in $M_g$ under $\mathrm{do}(X=x)$ and its value in the original model under $\mathrm{do}(X=x^\ast)$, enter the same counterfactual, and their joint law is not determined by experiments (the kite construction, with invertible downstream tables), which makes the effect non-identifiable; $x\neq x^\ast$ is needed, since for $x=x^\ast$ the effect is an ordinary experiment. For (2), the two rules move blocked edges towards $X$ without changing the effect, and once all blocked edges leave $X$ each variable appears in a single world, so the Markovian factorization gives the edge g-formula. A good expansion adds pages for the modified model $M_g$, the two effect-preserving rules, the kite construction and the edge g-formula.

## Depends on

- [Average natural direct effect](../../probabilistic-graphical-models/natural-direct-and-indirect-effects/nde.md)
- [Average natural indirect effect](../../probabilistic-graphical-models/natural-direct-and-indirect-effects/nie.md)
- [The mediation formula for the NDE](../../probabilistic-graphical-models/natural-direct-and-indirect-effects/mediation-formula-nde.md)
- [Nested counterfactual](../../probabilistic-graphical-models/natural-direct-and-indirect-effects/nested-counterfactual.md)

## Proof depends on

- [Average natural direct effect](../../probabilistic-graphical-models/natural-direct-and-indirect-effects/nde.md)
- [The mediation formula for the NDE](../../probabilistic-graphical-models/natural-direct-and-indirect-effects/mediation-formula-nde.md)
- [Nested counterfactual](../../probabilistic-graphical-models/natural-direct-and-indirect-effects/nested-counterfactual.md)
- [Sequential exchangeability and the g-formula](../../probabilistic-graphical-models/sequential-exchangeability-and-the-g-formula.md)

## Sources

- C. Avin, I. Shpitser, J. Pearl, *Identifiability of path-specific effects*, Proceedings of IJCAI 2005, pp. 357-363, 2005. Definitions 9-10, Theorem 2 (rules R1-R2), Lemma 2 and Theorems 3-5. [https://www.ijcai.org/Proceedings/05/Papers/0886.pdf](https://www.ijcai.org/Proceedings/05/Papers/0886.pdf)
- I. Shpitser, *Counterfactual graphical models for longitudinal mediation analysis with unobserved confounding*, Cognitive Science 37(6):1011-1035, 2013. Sections 4-5 (identification of path-specific effects; recanting district criterion). <https://doi.org/10.1111/cogs.12058>
