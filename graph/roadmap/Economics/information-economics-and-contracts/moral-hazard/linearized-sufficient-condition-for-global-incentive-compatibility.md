# Linearized sufficient condition for global incentive compatibility

An agent chooses an action

$$
a = (a_1, \dots, a_m) \in A = \prod_{j=1}^m [\underline a_j, \bar a_j],
$$

which determines the joint distribution $F(\cdot \mid a)$ of $n \ge 1$ verifiable signals on the box $X = \prod_{i=1}^n [\underline x_i, \bar x_i]$, with strictly positive density $f(x \mid a)$ that is continuously differentiable in $a$. The distribution $F(x \mid a)$ has no mass points, distinct actions induce distributions that differ on a set of positive measure, and $F$ is continuously differentiable in $x$ and $a$ as needed. The agent's utility of money $v$ is strictly increasing, strictly concave and $2n + 1$ times differentiable, and his cost $c$ is differentiable, strictly increasing and convex. Facing a wage schedule $w : X \to \mathbb{R}$, he gets

$$
EU(a) = \int_X v(w(x))\, f(x \mid a)\, dx - c(a)
$$

(assumed to exist). For $a^* \in \operatorname{int}(A)$, the contract is *globally incentive compatible* for $a^*$ (G-IC$_{a^*}$) if $EU(a^*) \ge EU(a)$ for all $a \in A$, and *locally incentive compatible* (L-IC$_{a^*}$) if $\int v(w(x))\, f_{a_j}(x \mid a^*)\, dx = c_j(a^*)$ for all $j$, where subscripts denote partial derivatives. Let

$$
f^L(x \mid a, a^*) = f(x \mid a^*) + \sum_{j=1}^m (a_j - a_j^*)\, f_{a_j}(x \mid a^*)
$$

be the tangent plane of the density in $a$ at $a^*$ (a signed "density" that integrates to one but need not be nonnegative).

**Theorem.** Let $a^* \in \operatorname{int}(A)$ and let $w$ be L-IC$_{a^*}$. If

$$
\int_X v(w(x))\, f^L(x \mid a, a^*)\, dx \ \ge\ \int_X v(w(x))\, f(x \mid a)\, dx \quad \text{for all } a \in A,
$$

then $w$ is G-IC$_{a^*}$.

Under L-IC$_{a^*}$ the linearized expected utility $\int v(w) f^L(\cdot \mid a, a^*) - c^L(a \mid a^*)$, with $c^L$ the tangent plane of $c$, is constant in $a$ and equal to $EU(a^*)$; convexity of $c$ gives $c^L \le c$, so the displayed comparison of two "risky prospects" yields $EU(a^*) \ge EU(a)$. This turns validity of the first-order approach into a stochastic-dominance question: for instance, with one signal and one action, convexity of $F(x \mid a)$ in $a$ makes $F^L$ first-order dominate $F$, so every monotone L-IC contract is G-IC.

## Depends on

None: the statement introduces every object it uses.

## Proof depends on

None: the source proof uses only the model and its own computations.

## Sources

- R. Kirkegaard, "A unifying approach to incentive compatibility in moral hazard problems", *Theoretical Economics* 12(1) (2017), 25–51, <https://doi.org/10.3982/te2008>: Section 2 (model, G-IC$_{a^*}$, L-IC$_{a^*}$), Section 3.1 (tangent planes, conditions (3)–(6)) and Proposition 1; Section 3.2 for the one-signal illustration. Read in the published version (open access).
