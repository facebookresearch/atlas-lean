# Representation of preferences over menus under short-run coarseness

*Setting.* Let $B$ be a finite set of actions with $|B| \ge 2$, $\Delta(B)$ the set of lotteries on $B$ with the weak convergence topology, and $\mathcal X$ the set of nonempty closed subsets of $\Delta(B)$ (menus) with the Hausdorff metric; $\succsim$ is a preference on $\mathcal X$. Menus are mixed by

$$\alpha x + (1-\alpha) y = \{\alpha\beta + (1-\alpha)\gamma : \beta \in x, \gamma \in y\},$$

and $\mathrm{co}(x)$ is the convex hull of $x$. Fix $b_* \in B$. For lotteries, $\beta \ge_D \beta'$ if $\beta(b_*) \le \beta'(b_*)$ and $\beta(b) \ge \beta'(b)$ for all $b \ne b_*$; for menus, $x \ge_D x'$ if every $\beta' \in x'$ has some $\beta \in x$ with $\beta \ge_D \beta'$. For $p \in [0, 1]$ let

$$x_p = p\,\Delta(B) + (1-p)\, b_* = \{p q + (1-p)\delta_{b_*} : q \in \Delta(B)\}.$$

Let $N = \{u \in \mathbb R^B_+ : u(b_*) = 0,\ \max_B u = 1\}$ and $u(\beta) = \sum_b \beta(b) u_b$.

The axioms, for all menus $x, x', y$:

- Order: $\succsim$ is complete and transitive.
- Monotonicity: $x' \supseteq x$ implies $x' \succsim x$.
- Indifference to randomization: $x \sim \mathrm{co}(x)$.
- Nondegeneracy: $x' \succ x$ for some menus.
- Preference convexity: $x' \succsim x$ implies $\alpha x' + (1-\alpha) x \succsim x$ for $\alpha \in [0, 1]$.
- Worst: $x \ge_D x'$ implies $x \sim x \cup x'$.
- Certainty independence: for $p \in [0, 1]$ and $0 < \alpha < 1$, $x' \succsim x$ iff $\alpha x' + (1-\alpha) x_p \succsim \alpha x + (1-\alpha) x_p$.
- Mild continuity: for every menu $x$, $\{p \in [0, 1] : x_p \succsim x\}$ and $\{p \in [0, 1] : x_p \precsim x\}$ are closed.

**Theorem.** $\succsim$ on $\mathcal X$ satisfies order, monotonicity, indifference to randomization, nondegeneracy, preference convexity, worst, certainty independence and mild continuity if and only if it is represented by

$$W^{MP}(x) = \min_{\pi \in \Pi} \int_N \max_{\beta \in x} u(\beta)\, d\pi(u)$$

for a convex weak*-compact set $\Pi$ of Borel probability measures on $N$. Moreover, there is a smallest such $\Pi$ (under inclusion); it is a singleton if and only if $x \sim x'$ implies $\alpha x + (1-\alpha) x' \precsim x$ for all menus $x, x'$ and $\alpha \in [0, 1]$.

## Expansion

Statement prerequisites:

None beyond the definitions on this page.

## Sources

- L. G. Epstein, M. Marinacci and K. Seo, "Coarse contingencies and ambiguity", *Theoretical Economics* 2 (2007), 355–394, <https://www.econometricsociety.org/publications/theoretical-economics/2007/12/13/Coarse-contingencies-and-ambiguity>, Section 2 (primitives, footnotes 6 and 9, Order, Continuity, Monotonicity, Independence, Indifference to randomization, the set $N$) and Section 3 (Nondegeneracy, Preference convexity, $\ge_D$, Worst, Certainty independence, Mild continuity, (5), Theorem 1). 360–365. The page takes menus nonempty. Theorem 1 assumes $\Delta(B)$ has more than one point ($B \succ \{b_*\}$ follows from its axioms); the page states $|B| \ge 2$.
