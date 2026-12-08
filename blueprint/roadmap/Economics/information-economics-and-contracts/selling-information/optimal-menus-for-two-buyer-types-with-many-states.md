# Optimal menus for two buyer types with many states

In [selling experiments](selling-experiments-to-a-privately-informed-buyer.md), let $J = I$ and $u_{ii} = u_i > 0$, $u_{ij} = 0$ for $i \ne j$, and let the type be $\theta^H$ with probability $\gamma \in (0, 1)$ and $\theta^L$ otherwise, where $\theta^H$ has full support, $V(\bar E, \theta^H) > V(\bar E, \theta^L)$, and the states are ordered so that $\theta^L_1/\theta^H_1 \le \dots \le \theta^L_I/\theta^H_I$. Let $i_s = \min\{i : \gamma \le \theta^L_i/\theta^H_i\}$, which exists because the last ratio is at least $1$, and

$$
R(j) = \sum_{i=j}^I(\theta^H_i - \theta^L_i)u_i - \max_i\theta^H_iu_i + \max_i\theta^L_iu_i,
$$

the rent of $\theta^H$ when $\theta^L$ is offered the experiment that drops the signals $s_i$, $i < j$, and reveals the other states. If $R(i_s) < 0$, suppose some $j$ has $R(j) > 0 > R(j + 1)$; such a $j$ is unique, call it the critical state $i_b$, and let $\pi^B = -R(i_b + 1)/(R(i_b) - R(i_b + 1)) \in (0, 1)$, the value that makes the rent of $\theta^H$ zero when $\theta^L$'s experiment drops the signals $s_i$, $i < i_b$, sends $s_{i_b}$ with probability $\pi^B$ in state $\omega_{i_b}$ and reveals the states after it. Then an optimal menu exists, and:

1. there is a state $i^\ast < I$ such that some optimal menu sells $\theta^L$ an experiment with $\pi_{ii} = 0$ for $i < i^\ast$ and $\pi_{ii} = 1$ for $i > i^\ast$;
2. if $R(i_s) \ge 0$, one can take $i^\ast = i_s$ and $\pi_{i^\ast i^\ast} = 1$; if $R(i_s) < 0$, then $i_b < i_s$, and one can take $i^\ast = \min\{i_s, i_b\} = i_b$ and $\pi_{i^\ast i^\ast} = \pi^B$, and the rent of $\theta^H$ is $0$;
3. if moreover $\theta^L$ and $\theta^H$ are *strongly congruent*, that is, they have the same optimal action $a_i$ without information and $\theta^L = \lambda\theta^H + (1 - \lambda)\delta_{\omega_i}$ for some $\lambda \in [0, 1]$, then some optimal menu gives $\theta^L$ no information or $\bar E$.

## Depends on

- [Selling experiments to a privately informed buyer](selling-experiments-to-a-privately-informed-buyer.md)

## Proof depends on

None.

## Sources

- D. Bergemann, A. Bonatti and A. Smolin, "The design and price of information", *American Economic Review* 108(1) (2018), 1–49, <https://doi.org/10.1257/aer.20161079>: Section V, the relaxed problem (27)–(29), the likelihood-ratio order (30), Lemma 3 (Optimal Menu with Two Types), the threshold (33), $R$ and the critical state $i_b$, Lemma 4 (Information Rents with Two Types) with the value (A10) of $\pi_{i_b i_b}$ in its proof, the definition of strong congruence and part (i) of Proposition 6 (Informativeness of the Optimal Experiment), with proofs in the Appendix. The page assumes $\theta^H$ has full support, which the likelihood ratios in (30) need, assumes that a critical state $i_b$ exists when $R(i_s) < 0$, and states the results for some optimal menu. The value of $\pi_{i^\ast i^\ast}$ when $R(i_s) < 0$ is the one the source's proof gives in (A10).
