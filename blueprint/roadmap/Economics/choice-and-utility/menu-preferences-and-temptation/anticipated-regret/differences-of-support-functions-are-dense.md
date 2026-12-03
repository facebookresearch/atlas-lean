# Differences of support functions are dense

Let $Z$ be a finite set with $|Z| \ge 2$,

$$\mathcal U = \{u \in \mathbb R^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\}$$

(a compact subset of $\mathbb R^Z$), and $u(p) = u \cdot p$ for $p \in \Delta(Z)$. For a nonempty closed $A \subseteq \Delta(Z)$, its *support function* is $\sigma_A(u) = \max_{p \in A} u \cdot p$, a continuous function on $\mathcal U$. Mixtures of sets are

$$\lambda A + (1-\lambda) B = \{\lambda a + (1-\lambda) b : a \in A, b \in B\}.$$

$p^*$ is the uniform lottery.

Let

$$H^* = \{s(\sigma_A - \sigma_B) : s \ge 0,\ A, B \subseteq \Delta(Z) \text{ nonempty closed convex}\}.$$

**Lemma.** $H^*$ is a linear subspace of $C(\mathcal U)$, closed under pointwise maximum and minimum, containing the constants, and dense in $C(\mathcal U)$ for the sup norm.

## Depends on

None beyond the definitions on this page.

## Proof depends on

- [Support functions of menus](support-functions-of-menus.md)
- [Stone–Weierstrass theorem for lattices of continuous functions](../../../../Topology/function-spaces/stone-weierstrass-lattice.md)

Proof. Write $\mathcal K$ for the nonempty closed convex subsets of $\Delta(Z)$; mixtures and convex hulls of unions of members of $\mathcal K$ are again in $\mathcal K$.

- *Common scale.* Given $f = s(\sigma_A - \sigma_B)$ and $g = t(\sigma_{A'} - \sigma_{B'})$ with $m = s + t > 0$, the mixture identity and $\sigma_{\{p^*\}} = 0$ give

    $$f = m(\sigma_{\frac sm A + \frac tm \{p^*\}} - \sigma_{\frac sm B + \frac tm \{p^*\}}),$$

    and likewise for $g$. So two elements of $H^*$ can always be written as $f = m(\sigma_A - \sigma_B)$ and $g = m(\sigma_C - \sigma_D)$ with the same $m \ge 0$.

- *Linear.*

    $$f + g = 2m(\sigma_{\frac12 A + \frac12 C} - \sigma_{\frac12 B + \frac12 D}),$$

    $-f = m(\sigma_B - \sigma_A)$, and $cf \in H^*$ for $c \ge 0$.

- *Lattice.*

    $$\max(f, g) = m[\max(\sigma_A + \sigma_D, \sigma_C + \sigma_B) - (\sigma_B + \sigma_D)] = 2m[\sigma_{\operatorname{conv}((\frac12 A + \frac12 D) \cup (\frac12 C + \frac12 B))} - \sigma_{\frac12 B + \frac12 D}] \in H^*,$$

    and $\min(f, g) = f + g - \max(f, g)$.

- *Constants.* With $C$ the ball of radius $\varepsilon = 1/|Z|$ around $p^*$, $\sigma_C - \sigma_{\{p^*\}} = \varepsilon$, so every real constant lies in $H^*$.
- *Strong separation.* If $x \ne y$ in $\mathcal U$, some coordinate $z$ has $x_z \ne y_z$. Then $h = \sigma_{\{\delta_z\}} - \sigma_{\{p^*\}} \in H^*$ has $h(u) = u_z$, and a combination $\alpha h + c$ takes any two prescribed values at $x$ and $y$. For $x = y$ a constant works.
- $\mathcal U$ is compact, so the lattice Stone–Weierstrass theorem gives density.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Appendix A (p. 290) defines $H^*$ and states that it is a dense linear subspace and a vector lattice. It cites the Supplemental material to Dekel, Lipman, Rustichini and Sarver (2007), Lemma 10, and Dekel, Lipman and Rustichini (2001), Lemma 11.
    - The derivation above, including the scale step and the lattice step, is the page's own.
