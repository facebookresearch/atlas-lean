# One-step backward tracing to first order in p

This page concerns one-step backward contact tracing in a stochastic SIR epidemic on a rooted random tree. It asks how the probability to still be infectious at a given infection age behaves when the tracing probability $p$ is small, to first order in $p$.

**Model.** A stochastic SIR epidemic spreads on a rooted random tree in which every node has an i.i.d. number $K$ of downstream edges; initially only the root is infected. A node is downstream of another node if the shortest path from the root to it passes through that other node, and a downstream edge of a node connects it to a downstream node. Along each edge, contacts occur at rate $\beta$ and transmit from infected to susceptible. An infected individual recovers undetected at rate $\alpha$ or is diagnosed at rate $\sigma$; a diagnosed individual becomes an index case, and each infected neighbor of an index case is found with probability $p$. In **backward** tracing an individual can be found only through its infectees (downstream index cases). In **one-step** tracing, traced individuals do not become index cases themselves. Let $\kappa^-(a)=\kappa_o^-(a)$ be the probability that an infected individual is still infectious at infection age $a$ under one-step backward tracing; without tracing it is $\hat\kappa(a)=e^{-(\alpha+\sigma)a}$. Write $\mathbb{E}K$ for the expected number of downstream edges. $K$ has finite moments when $\mathbb{E}[K^n]$ is finite for every $n\ge 1$. $O(p^2)$ denotes a term bounded by a constant times $p^2$ as $p\to 0$, at fixed $a$.

**Theorem.** For $\beta\ne\alpha+\sigma$ and $K$ with finite moments, the probability $\kappa^-=\kappa_o^-$ under one-step backward tracing satisfies

$$\kappa^-(a)=\hat\kappa(a)\left(1+\frac{p\sigma\,\mathbb{E}K}{\alpha+\sigma-\beta}\big(e^{-\beta a}-\hat\kappa(a)\big)-\frac{p\sigma\,\mathbb{E}K}{\alpha+\sigma}\big(1-\hat\kappa(a)\big)\right)+O(p^2).$$

## Remarks

**The source’s claims beyond the statement above.** One-step and recursive backward tracing agree to first order in $p$ and differ only at order $p^2$ (Okolie and Müller, Section 2.1, Propositions 2.2 and 2.4).

## Sources

- Augustine Okolie and Johannes Müller, "Exact and approximate formulas for contact tracing on random trees", arXiv:1910.06860 (2019), Section 2.1, Proposition 2.4, <https://doi.org/10.48550/arXiv.1910.06860>.
