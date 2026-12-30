# Linearized sufficient condition for global incentive compatibility

Let $A \subseteq \mathbb{R}^m$ be a convex set of actions and $X \subseteq \mathbb{R}^n$ a set of signals, where $m,n$ are nonnegative integers. An agent has a cost $c : \mathbb{R}^m \to \mathbb{R}$ convex on $A$, utility of money $v : \mathbb{R} \to \mathbb{R}$ and a wage schedule $w : \mathbb{R}^n \to \mathbb{R}$. For a real function $f(x \mid a)$ of $x \in \mathbb{R}^n$ and $a \in \mathbb{R}^m$, put

$$
EU(a) = \int_X v(w(x))\, f(x \mid a)\, dx - c(a).
$$

When $f$ is the signal density given the action and the integral exists, $EU(a)$ is net expected utility. The theorem does not require $f$ to be a density. Integrals use Lebesgue measure restricted to $X$ and are taken as zero for nonintegrable functions. The empty signal set is allowed, and $\mathbb{R}^0$ is a singleton.

Fix $a^* \in A$ at which $c$ is differentiable. For $j=1,\dots,m$, write $f_{a_j}(x \mid a^*)$ and $c_j(a^*)$ for the partial derivatives in action coordinate $j$ at $a^*$, taking a missing derivative to be zero. Define the linearization (the tangent plane when $f$ is differentiable in the action) by

$$
f^L(x \mid a, a^*) = f(x \mid a^*) + \sum_{j=1}^m (a_j - a_j^*)\, f_{a_j}(x \mid a^*).
$$

The wage schedule is *locally incentive compatible* (L-IC$_{a^*}$) if for each $j$ the integrand below is integrable on $X$ and

$$
\int_X v(w(x))\, f_{a_j}(x \mid a^*)\, dx = c_j(a^*).
$$

For $m=0$ there are no local conditions and the sum is empty.

**Theorem.** Suppose $v(w(x))\,f(x \mid a^*)$ is integrable on $X$ and $w$ is L-IC$_{a^*}$. If

$$
\int_X v(w(x))\, f^L(x \mid a, a^*)\, dx \ \ge\ \int_X v(w(x))\, f(x \mid a)\, dx \quad \text{for all } a \in A,
$$

then $w$ is *globally incentive compatible* (G-IC$_{a^*}$): $EU(a^*) \ge EU(a)$ for every $a \in A$.

**Kirkegaard's model (Section 2 and Proposition 1).** In the box case

$$
A = \prod_{j=1}^m [\underline a_j, \bar a_j], \qquad
X = \prod_{i=1}^n [\underline x_i, \bar x_i],
$$

$a^*$ is interior to $A$ and $n \ge 1$. The action determines the joint distribution $F(\cdot \mid a)$ of the verifiable signals, with strictly positive density $f(x \mid a)$ continuously differentiable in $a$. The distribution has no mass points, distinct actions induce distributions differing on a set of positive measure, and $F$ is continuously differentiable in $x$ and $a$ as needed. Here $v$ is strictly increasing, strictly concave and $2n+1$ times differentiable, and $c$ is differentiable, strictly increasing and convex. The wage schedule is specified on $X$ and $EU(a)$ is assumed to exist for every feasible action.

## Remarks

The source's claims beyond the statement above. The linear approximation $f^L$ may take negative values, although its total mass over $X$ is one (Kirkegaard, Section 3.1, p. 33). With a scalar signal and a scalar action, the theorem applies to a nondecreasing wage schedule satisfying the local incentive conditions if $a\mapsto F(x\mid a)$ is convex at every signal threshold $x$ (Kirkegaard, Section 3.2, p. 34, with the signed-density comparison in Section 3.1, equations (5)–(6)).

## Sources

- R. Kirkegaard, "A unifying approach to incentive compatibility in moral hazard problems", *Theoretical Economics* 12(1) (2017), 25–51, <https://doi.org/10.3982/te2008>: Section 2 (model, G-IC$_{a^*}$, L-IC$_{a^*}$), Section 3.1 (tangent planes, conditions (3)–(6)) and Proposition 1; Section 3.2 for the one-signal illustration. Read in the published version (open access).
