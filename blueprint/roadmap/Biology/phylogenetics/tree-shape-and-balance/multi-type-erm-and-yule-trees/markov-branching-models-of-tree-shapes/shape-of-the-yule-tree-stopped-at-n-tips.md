# Shape of the Yule tree stopped at n tips

This page identifies the law of the tree shape traced by the genealogy of a Yule pure-birth population. The population grows from one particle until it has $n$ particles, and the order of its splits is then forgotten.

**Setting.** In a *Yule* (pure-birth) process, every particle splits into two new particles independently of the others and at the same rate $b>0$. Started from one particle and stopped when there are $n$ particles, its genealogy is a rooted binary tree with $n$ tips, ranked by the chronological order of its splits. Let $\mathbb T_n$ be the set of rooted binary tree shapes with $n$ labelled tips. A *ranked* labelled tree is a tree in $\mathbb T_n$ together with a total order on its internal vertices in which every vertex comes before its descendants. The *ERM* (equal rates Markov, or Yule–Harding) law $P_n^{\rm erm}$ on $\mathbb T_n$ is the law of a uniform ranked labelled tree with $n$ tips once its ranking is forgotten. The *ERM shape law* is the law of the unlabelled tree shape of a $P_n^{\rm erm}$-tree.

**Proposition.** The Yule pure-birth tree stopped at $n$ tips has the ERM shape law ($n\ge2$). With the chronological order of its splits forgotten, its unlabelled tree shape has the same law as the shape of a $P_n^{\rm erm}$-tree with its labels forgotten.

## Sources

- Amaury Lambert, "Probabilistic Models for the (sub)Tree(s) of Life", arXiv:1603.03705: Propositions 3.4–3.6 (Yule tree shape law). <https://doi.org/10.48550/arXiv.1603.03705> Published version: Brazilian Journal of Probability and Statistics 2017, 31(3) 415-475, <https://doi.org/10.1214/16-BJPS320>.
