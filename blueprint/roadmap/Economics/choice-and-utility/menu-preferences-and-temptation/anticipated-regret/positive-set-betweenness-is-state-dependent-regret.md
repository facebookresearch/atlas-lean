# Multiple-temptation self-control and state-dependent regret are the same preferences

*Setting.* $Z$ is a finite set of prizes with at least two elements, menus are the nonempty closed subsets of $\Delta(Z)$, and

$$\mathcal U = \{u \in \mathbb R^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\},$$

with expected-utility functions identified with vectors in $\mathbb R^Z$.

- A *no-uncertainty representation* of a preference $\succsim$ on menus is a function representing $\succsim$ of the form

    $$V(A) = \max_{p \in A} \Big[v(p) + \sum_{i \in I} t_i(p)\Big] - \sum_{i \in I} \max_{q \in A} t_i(q),$$

    with $I$ finite and $v$ and every $t_i$ expected-utility functions. This is the representation characterized by positive set betweenness in Dekel, Lipman and Rustichini (2009).

- A *state-dependent regret representation* is a function representing $\succsim$ of the form

    $$V(A) = \max_{p \in A} \sum_{i \in I} \alpha_i \Big[u_i(p) - K_i\big(\max_{q \in A} u_i(q) - u_i(p)\big)\Big],$$

    with $I$ finite, $u_i \in \mathcal U$, $K_i \ge 0$, $\alpha_i \ge 0$ and $\sum_i \alpha_i = 1$.

**Theorem.** Let $\succsim$ be a preference on menus under which some two menus are not indifferent. Then $\succsim$ has a no-uncertainty representation if and only if it has a state-dependent regret representation.

## Depends on

None beyond the definitions on this page. The no-uncertainty representation is the one characterized in Dekel, Lipman and Rustichini's temptation paper; the definition used here is stated inline.

## Proof depends on

None beyond the statement prerequisites. For "if", take $v = \sum_i \alpha_i u_i$ and $t_i = \alpha_i K_i u_i$. For "only if", write each $t_i = \alpha_i u_i + \beta_i$ and $v - \sum_i t_i = \alpha_0 u_0 + \beta_0$ with $u_i \in \mathcal U$ and $\alpha_i \ge 0$. Set $K_i = 1$ for $i \in I$ and $K_0 = 0$, drop the constant, and normalize the weights. Some $\alpha_i$ is positive: if every $\alpha_i$ were $0$, $V$ would be constant and all menus would be indifferent. This follows the source's proof.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>.
    - Locations: Section 4.3 (the no-uncertainty representation as quoted from Dekel, Lipman and Rustichini; Axiom 8; Definition 5; Theorem 7 and its proof).
    - The page assumes $|Z| \ge 2$ and that some two menus are not indifferent.
