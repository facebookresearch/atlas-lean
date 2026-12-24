# Recursive backward-tracing equation on trees

This page concerns a stochastic SIR epidemic with contact tracing on a rooted random tree. It asks for the probability that an infected individual is still infectious at a given infection age when only recursive backward tracing acts: individuals are found only through their infectees, and traced individuals become index cases too.

**Model.** A stochastic SIR epidemic spreads on a rooted random tree in which every node has an i.i.d. number $K$ of downstream edges, with probability generating function $G(s)=\mathbb{E}[s^K]$; initially only the root is infected. A node is downstream of another node if the shortest path from the root to it passes through that other node, and a downstream edge of a node connects it to a downstream node. Along each edge, contacts occur at rate $\beta$ and transmit from infected to susceptible. An infected individual recovers undetected at rate $\alpha$ or is diagnosed at rate $\sigma$; a diagnosed individual becomes an index case, and each infected neighbor of an index case is found with probability $p$. In **backward** tracing an individual can be found only through its infectees (downstream index cases). In **recursive** tracing, traced individuals become index cases too. The generation $i$ of a node is its distance from the root. Let $\kappa_{r,i}^-(a)$ be the probability that an infected individual of generation $i$ is still infectious at infection age $a$ under recursive backward tracing. In the integral below, $\tilde a$ runs over the focal individual's infection ages in $[0,a]$.

**Theorem.** Under recursive backward tracing, $\kappa_{r,i}^-$ does not depend on the generation $i$, and its common value $\kappa_r^-$ satisfies

$$\kappa_r^-(a)=e^{-(\alpha+\sigma)a}\,G\!\left(1-p\int_0^a\big[1-e^{-\beta(a-\tilde a)}\big]\Big[-\tfrac{d}{d\tilde a}\kappa_r^-(\tilde a)-\alpha\kappa_r^-(\tilde a)\Big]\,d\tilde a\right).$$

## Remarks

**The source’s claims beyond the statement above.** Analogous recursions hold for forward tracing (found through one’s infector, now generation-dependent), and the full process combines the two; the homogeneously mixing results are recovered as a limit (Okolie and Müller, Section 2.2, Theorem 2.8; Section 2.3; Section 2.1.3, Propositions 2.5–2.6).

## Sources

- Augustine Okolie and Johannes Müller, "Exact and approximate formulas for contact tracing on random trees", arXiv:1910.06860 (2019), Section 2.1, Theorem 2.1, <https://doi.org/10.48550/arXiv.1910.06860>.
