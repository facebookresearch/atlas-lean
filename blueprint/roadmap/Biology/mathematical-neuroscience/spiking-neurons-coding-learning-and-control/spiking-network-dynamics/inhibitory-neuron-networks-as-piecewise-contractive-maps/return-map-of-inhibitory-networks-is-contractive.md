# Return map of inhibitory networks is contractive

This page is about a network of $n \ge 3$ pacemaker neurons coupled by instantaneous inhibitory synapses. The question is which properties hold for the map that sends the state just after one spike to the state just after the next spike, on a suitable set of post-spike states.

**Neural model.** Consider $n \ge 3$ inhibitory neurons with state $V = (V_1, \dots, V_n) \in Q = [-1,1]^n$. Between spikes each potential obeys

$$\frac{dV_i}{dt} = \gamma_i(V_i), \qquad \gamma_i \in C^1([-1,1]),\quad \gamma_i > 0,\quad \gamma_i' < 0 \text{ on } [-1,1]\qquad\text{(1)}$$

These are pacemaker neurons with dissipative free evolution, for example $\gamma_i(V) = \beta_i - \alpha_iV$ with $0 < \alpha_i < \beta_i$. When a single neuron $i$ reaches the threshold $1$, it resets and inhibits all the others instantaneously:

$$V_i \mapsto 0, \qquad V_j \mapsto \max\{-1,\ V_j - H_{ij}\}\quad (j \ne i),\qquad\text{(6)–(7)}$$

The constants are $H_{ij} > 0$, so the inhibitory graph is complete and $\epsilon_0 = \min_{i\ne j}H_{ij} > 0$ (8). Let $\Gamma = \min_i\min_{V\in[1/4,3/4]}|\gamma_i'(V)|$. Assume the relatively large dissipation conditions

$$\max_{i\ne j}H_{ij} < \frac14, \qquad \max_{i,j}|\gamma_i(3/4) - \gamma_j(3/4)| < \frac{\Gamma}{4}, \qquad \frac{\max_{i\ne j}H_{ij}}{\min_{i\ne j}H_{ij}} - 1 < \frac{\Gamma}{4\max_i\gamma_i(3/4)}.\qquad\text{(9)–(11)}$$

**Section and return map.** Let $t_i(V_i)$ be the time at which neuron $i$, evolving by (1) from $V_i$, reaches $1$. Let $\bar t(V) = \min_i t_i(V_i)$ be the first spiking time. Let $B^+ = \{V \in Q : V_k = 0 \text{ for some } k,\ 0 \le V_j \le 1 - \epsilon_0 \text{ for all } j\}$. Its pieces are $B_i^+ = \{V \in B^+ : \bar t(V) = t_i(V_i)\}$, the states from which neuron $i$ fires next. For $V \in B_i^+$, $f_i(V)$ is the state obtained by following (1) up to time $\bar t(V)$ and then applying (6)–(7) for neuron $i$. The return map is $F = \{f_i\}$. It is multi-defined where several neurons reach the threshold together. $F$ has the separation property if $f_i(B_i^+) \cap f_j(B_j^+) = \emptyset$ for all $i \ne j$.

**Theorem.** Under these hypotheses there is a Poincaré section $B^+ = \bigcup_i B_i^+$, homeomorphic to an $(n-1)$-dimensional compact ball and made of the states in which some neuron has just been reset ($V_i = 0$), reached from every initial state, such that the return map $F : B^+ \to B^+$:
1. is piecewise continuous, the piece $B_i^+$ being determined by which neuron fires next;
2. is injective on each piece and has the separation property;
3. is uniformly, but not infinitely, contractive on each piece: there are $0 < \sigma < \lambda < 1$ and a distance with $\sigma\,\mathrm{dist}(V,W) \le \mathrm{dist}(f_i(V), f_i(W)) \le \lambda\,\mathrm{dist}(V,W)$.

## Proof sketch

Inhibition is what produces the separation property: after neuron $i$ fires, all others are pushed down, so the post-spike states of different firing neurons cannot coincide.

## Sources

- E. Catsigeras, A. Rovella and R. Budelli, "Contractive piecewise continuous maps modeling networks of inhibitory neurons", *International Journal of Pure and Applied Mathematics* 61(4) (2010), 381–407. Preprint version: arXiv:0805.2695 (2008), Corollary 2.13, <https://doi.org/10.48550/arXiv.0805.2695>.
