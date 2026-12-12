# Every regret representation is an additive expected-utility representation

*Setting.* $Z$ is a finite set of prizes with $|Z| \ge 2$, menus are the nonempty closed subsets of $\Delta(Z)$,

$$\mathcal U = \{u \in \mathbb R^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\},$$

and a regret representation $(\mu, K)$ is a Borel probability measure $\mu$ on $\mathcal U$ with a constant $K \ge 0$ such that

$$V(A) = \max_{p \in A} \int_{\mathcal U} [u(p) - K(\max_{q \in A} u(q) - u(p))]\, \mu(du)$$

represents the preference.

An *additive EU representation* of a preference $\succsim$ on menus is a finite, countably additive signed Borel measure $\nu$ on $\mathcal U$ such that $V(A) = \int_{\mathcal U} \max_{p \in A} u(p)\, \nu(du)$ represents $\succsim$.

**Lemma.** If $(\mu, K)$ is a regret representation with value function $V$, then there is a finite signed Borel measure $\nu$ on $\mathcal U$ with $V(A) = \int_{\mathcal U} \max_{p \in A} u(p)\, \nu(du)$ for every menu $A$.

## Expansion

Statement prerequisites:

None beyond the definitions on this page.

Proof prerequisites:

None beyond the statement prerequisites. The source's argument:

- Write

    $$V(A) = \max_{p \in A} (1+K)\int u(p)\,\mu(du) - K \int \max_{q \in A} u(q)\, \mu(du).$$

- The expected-utility function $(1+K)\int u\,\mu(du)$ has coordinates summing to $0$, so it equals $\alpha \bar u$ for some $\bar u \in \mathcal U$ and $\alpha \ge 0$.
- Set $\nu = \alpha \delta_{\bar u} - K \mu$.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Section 3.1, Lemma 1 and its proof (equation (4) is the rearranged regret representation). (not read; unverified)
    - When $(1+K)\int u\,\mu(du) = 0$, the page takes $\bar u \in \mathcal U$ arbitrary with $\alpha = 0$; the page assumes $|Z| \ge 2$.
