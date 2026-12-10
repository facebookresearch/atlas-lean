# Logarithmic vision yields near-shortest paths

In a supercritical bond percolation maze on the square lattice, this page asks how far a walker must see to travel between two distant points of the infinite cluster. The question is whether a view of radius logarithmic in the distance lets it follow a path almost as short as the shortest crossing of a logarithmic-width strip.

Consider bond percolation on $\mathbb{Z}^2$ with edge-open probability $p > p_c = 1/2$, conditioned on the almost-sure events that the open edges have a unique infinite cluster $C^\infty$ and all closed clusters are finite. Use the sup-norm $\|(x, y)\| = \max(|x|, |y|)$. Let $s = (0, 0)$ and $t = (d, 0)$ lie in $C^\infty$. For $\alpha > 0$ let $S_\alpha = [0, d] \times [-W/2, W/2]$ be the strip of width $W = \alpha \log d$, and let $\tilde D_\alpha$ be the length of a shortest path in $S_\alpha \cap C^\infty$ joining its left border $\{0\} \times [-W/2, W/2]$ to its right border $\{d\} \times [-W/2, W/2]$. Let $\alpha'$ be the threshold of [Crossing of a logarithmic-width percolated strip](crossing-of-a-logarithmic-width-percolated-strip.md): for every $\alpha > \alpha'$, with high probability such a path exists, so $\tilde D_\alpha < \infty$. A walker has **vision radius** $r$ if at node $u$ it sees every edge of the ball $B_r(u) = \{v : \|v - u\| \le r\}$ and may compute arbitrarily with that view. "With high probability" means with probability at least $1 - 1/d^2$.

**Theorem.** There is $\alpha_0 \ge \alpha'$ such that for every $\alpha > \alpha_0$ and every $\epsilon > 0$ there are constants $\gamma > \alpha$ and $d_0$, independent of $d$, such that for all $d \ge d_0$, with high probability, a walker with vision radius $\gamma \log d$ finds a path from $s$ to $t$ of length at most $(1 + \epsilon)\, \tilde D_\alpha$.

The source prints Theorem 3 as "Consider the percolated strip with a sufficiently large $\alpha$ as given by Lemma 1. Assume that $d$ is sufficiently large. For any $\epsilon > 0$, there exists a constant $\gamma > \alpha$ such that w.h.p, an agent with vision-radius of $\gamma \log d$ can find a path from $s$ to $t$ whose length is at most $(1 + \epsilon)\tilde D$." Read literally, the threshold on $d$ would be uniform in $\epsilon$, and $\gamma$ could vary with $d$. The page fixes the quantifiers as the proof uses them: the proof fixes constants $\gamma \gg \beta \gg \alpha$ with $\beta > c\alpha/\epsilon$, none depending on $d$, and then takes $d$ large enough for its high-probability bounds.

## Depends on

- [Crossing of a logarithmic-width percolated strip](crossing-of-a-logarithmic-width-percolated-strip.md)
- [Critical probability of the square lattice](../../../../../Probability/percolation/phase-transition/critical-probability-of-the-square-lattice/pc-two-eq-half.md)
- [Percolation critical probability](../../../../../Probability/percolation/phase-transition/percolation-probability-and-critical-point/pc.md)

## Proof depends on

- [Crossing of a logarithmic-width percolated strip](crossing-of-a-logarithmic-width-percolated-strip.md)
- [Critical probability of the square lattice](../../../../../Probability/percolation/phase-transition/critical-probability-of-the-square-lattice/pc-two-eq-half.md)

## Expansion

The walker works in phases. In each phase it walks along a shortest path inside its ball to a node of the strip about $\beta \log d$ further to the right, for constants $\gamma \gg \beta \gg \alpha$. The Antal-Pisztora theorem says that chemical distance in the cluster is at most a constant times the sup-norm distance, except with exponentially small probability. It keeps the detour to the reference shortest path within $c\alpha \log d$, which is small compared with the $\beta \log d$ progress per phase. This gives a factor $1 + \epsilon$ per phase and, by a union bound over at most $d$ phases, overall. Simulations in the source show that $\tilde D_\alpha$ is very close to the global shortest distance, so a logarithmic view suffices to navigate the maze almost optimally. This supports the interpretation of experiments in which ant groups carry a load through a random maze of cubes. In simulations of such transport, simulated walkers with an extended sensing range, like the ants, escape deep traps much better than walkers with very local sensing.

## Sources

- A. Gelblum, E. Fonio, Y. Rodeh, A. Korman and O. Feinerman, *Ant collective cognition allows for efficient navigation through disordered environments*, eLife 9 (2020), e55195. DOI: <https://doi.org/10.7554/eLife.55195>. PMCID: PMC7332297. Appendix 3.1, Theorem 3.
- P. Antal and A. Pisztora, *On the chemical distance for supercritical Bernoulli percolation*, Annals of Probability 24 (1996), 1036-1048. Theorem 1.1.
