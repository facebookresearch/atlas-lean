# Linearized sufficient condition for global incentive compatibility

Let $m$ and $n$ be nonnegative integers. An agent chooses an action $a = (a_1, \dots, a_m)$ in a convex set $A \subseteq \mathbb R^m$, which determines a real function $f(x \mid a)$ of the signals $x \in \mathbb R^n$, their density in the source's model; signals are observed on a set $X \subseteq \mathbb R^n$. Let $v : \mathbb R \to \mathbb R$ be the agent's utility of money, $c : \mathbb R^m \to \mathbb R$ his cost, convex on $A$, and $w : \mathbb R^n \to \mathbb R$ a wage schedule, and let

$$
EU(a) = \int_X v(w(x))\, f(x \mid a)\, dx - c(a).
$$

All integrals are Lebesgue integrals over $X$, taken as $0$ when the integrand is not Lebesgue integrable on $X$. Let $a^* \in A$ be an action at which $c$ is differentiable, and write $f_{a_j}(x \mid a^*)$ and $c_j(a^*)$ for the partial derivatives of $f(x \mid \cdot)$ and of $c$ with respect to $a_j$ at $a^*$, read as $0$ where the derivative does not exist. The schedule $w$ is *locally incentive compatible* for $a^*$ (L-IC$_{a^*}$) if for every $j$ the integrand $v(w(x))\, f_{a_j}(x \mid a^*)$ is Lebesgue integrable on $X$ and $\int_X v(w(x))\, f_{a_j}(x \mid a^*)\, dx = c_j(a^*)$, and *globally incentive compatible* for $a^*$ (G-IC$_{a^*}$) if $EU(a) \le EU(a^*)$ for all $a \in A$. Let

$$
f^L(x \mid a, a^*) = f(x \mid a^*) + \sum_{j=1}^m (a_j - a_j^*)\, f_{a_j}(x \mid a^*)
$$

be the affine expression built from these coordinate derivatives at $a^*$.

**Theorem.** Suppose that the integrand $v(w(x))\, f(x \mid a^*)$ is Lebesgue integrable on $X$ and that $w$ is L-IC$_{a^*}$. If

$$
\int_X v(w(x))\, f(x \mid a)\, dx \ \le\ \int_X v(w(x))\, f^L(x \mid a, a^*)\, dx \quad \text{for all } a \in A,
$$

then $w$ is G-IC$_{a^*}$.

## Sources

- R. Kirkegaard, "A unifying approach to incentive compatibility in moral hazard problems", *Theoretical Economics* 12(1) (2017), 25–51, <https://doi.org/10.3982/te2008>: Section 2 (model, G-IC$_{a^*}$, L-IC$_{a^*}$), Section 3.1 (tangent planes, conditions (3)–(6)) and Proposition 1; numbering of the published version (open access). The source states the theorem for actions in a box with $a^*$ in its interior, $n \ge 1$ signals in a box, a distribution without mass points, continuously differentiable in the signals and the action, that differs between distinct actions on a set of positive measure, with a strictly positive density, a utility of money that is strictly increasing, strictly concave and $2n + 1$ times differentiable, and a cost that is differentiable, strictly increasing and convex, with $EU(a)$ assumed to exist for every action; the statement above drops these assumptions.
