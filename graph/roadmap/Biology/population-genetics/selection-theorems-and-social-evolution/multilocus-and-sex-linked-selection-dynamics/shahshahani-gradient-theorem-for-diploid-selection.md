# Shahshahani's gradient theorem for diploid selection

Continuous-time diploid viability selection at one locus is a gradient flow: with respect to the Shahshahani metric on the simplex, the allele-frequency dynamics is the gradient of half the mean fitness, so mean fitness increases at a rate equal to the additive genetic variance.

Let a diploid locus have alleles $1, \dots, n$ with symmetric Malthusian fitness matrix $M = (m_{ij})$, let $p$ lie in the open simplex $\Delta^{\circ} = \{p : p_i > 0, \sum_ip_i = 1\}$, with marginal fitnesses $m_i(p) = \sum_jm_{ij}p_j$ and mean fitness $\bar m(p) = \sum_{i,j}p_im_{ij}p_j$, and let $p$ evolve by $\dot p_i = p_i\big(m_i(p) - \bar m(p)\big)$. Equip the tangent space $\{v : \sum_iv_i = 0\}$ at $p$ with the Shahshahani inner product $g_p(v, w) = \sum_iv_iw_i/p_i$.

**Theorem (Shahshahani, 1979).** Under the hypotheses above, for every $p \in \Delta^{\circ}$ and every tangent vector $v$,

$$
g_p\big(\dot p, v\big) = \sum_{i=1}^n\big(m_i(p) - \bar m(p)\big)v_i = \tfrac12\,D\bar m(p)[v],
$$

so $\dot p$ is the Shahshahani gradient of $\tfrac12\bar m$. Consequently $\frac{d}{dt}\bar m(p(t)) = 2g_p(\dot p, \dot p) = 2\sum_ip_i(m_i - \bar m)^2$, which is the additive genetic variance in fitness, and $\bar m$ is strictly increasing along every non-stationary trajectory.

## Depends on

- [Marginal fitness of an allele](../natural-selection-fisher-s-theorem-and-the-price/marginal-fitness.md)

## Proof depends on

- [Marginal fitness of an allele](../natural-selection-fisher-s-theorem-and-the-price/marginal-fitness.md)
- [Fisher speed equals the variance in fitness](../natural-selection-fisher-s-theorem-and-the-price/fisher-information-form-of-the-fundamental-theorem/fisher-speed-equals-the-variance-in-fitness.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Diploid continuous-time selection equation and marginal fitnesses.
2. Shahshahani inner product and the identity $g_p(\dot p, v) = \tfrac12 D\bar m(p)[v]$.
3. Rate of increase of mean fitness as the additive genetic variance.

## Sources

- [S. Shahshahani, *A new mathematical framework for the study of linkage and selection*, Mem. Amer. Math. Soc. 17 (1979), no. 211](https://doi.org/10.1090/memo/0211)
