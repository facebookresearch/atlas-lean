# Goldman-Kearns bounds on the teaching dimension

The teaching dimension, the worst-case size of a smallest set of labeled examples that singles out a concept, satisfies combinatorial upper and lower bounds and is approximable by a greedy set-cover teacher.

Let $X$ be finite and $C \subseteq \{0,1\}^X$ with $|C| \ge 2$. A teaching set for $c \in C$ is $T \subseteq X$ such that $c$ is the only concept of $C$ agreeing with $c$ on $T$. The teaching dimension is $\operatorname{TD}(C) = \max_{c \in C} \min\{|T| : T \text{ teaches } c\}$.

**Theorem (Goldman-Kearns).** (i) $\operatorname{TD}(C) \le |C| - 1$, and $\operatorname{TD}(C) \le \operatorname{VCdim}(C) + |C| - 2^{\operatorname{VCdim}(C)}$. (ii) For every $c$, a teaching set of size at most $(1 + \ln |C|)$ times the optimum is found by the greedy set-cover algorithm that repeatedly adds the point eliminating the most remaining concepts. (iii) Computing an optimal teaching set is NP-hard in general. (iv) The teaching dimension is computed exactly for monotone monomials, monomials, orthogonal rectangles and several other classes, and $\operatorname{TD}$ and $\operatorname{VCdim}$ are incomparable in general.

## Expansion

Teaching a fixed $c$ is a set-cover instance: each point $x$ covers the concepts that disagree with $c$ at $x$, and a teaching set covers $C \setminus \{c\}$; greedy set cover gives the $1 + \ln|C|$ approximation and the reduction from set cover gives hardness. The bound by $|C| - 1$ follows since each new point can be chosen to eliminate at least one remaining concept; the VC-type bound refines this by noting that elimination is slow only inside shattered subcubes. A good expansion adds pages for teaching sets as set covers and the class-specific computations.

## Depends on

- [Fundamental theorem of statistical learning (binary, 0-1 loss)](../../../generalization-bounds-and-concentration/vc-and-natarajan-classes/fundamental-theorem-of-statistical-learning.md)

## Proof depends on

- [Sauer bound for the growth function](../../sample-complexity-and-combinatorial-dimensions/growth-function-and-sauer-closed-form/growth-function-le-sum.md)

## Sources

- Sally A. Goldman, Michael J. Kearns, *On the complexity of teaching*, Journal of Computer and System Sciences 50(1) (1995), Sections 3-5 (general bounds, set-cover approximation and computations for specific classes). <https://doi.org/10.1006/jcss.1995.1003>
