# Recursive teaching dimension is at most quadratic in VC dimension

Hu, Wu, Li and Wang proved that every finite concept class of VC dimension d has recursive teaching dimension at most a constant times d squared, the first bound polynomial in d.

**Theorem (Hu–Wu–Li–Wang, 2017).** For a finite concept class $C \subseteq \{0,1\}^X$ over a finite set $X$, a teaching set for $c \in C$ is a set $S \subseteq X$ such that $c$ is the only concept in $C$ agreeing with $c$ on $S$, and $\mathrm{TS}_{\min}(C) = \min_{c \in C}\min\{|S| : S \text{ teaches } c \text{ in } C\}$. The recursive teaching dimension is defined by repeatedly removing from $C$ the concepts attaining $\mathrm{TS}_{\min}$ of the current class: $\mathrm{RTD}(C) = \max_i\mathrm{TS}_{\min}(C_i)$ over the successive classes $C = C_0 \supsetneq C_1 \supsetneq \cdots$ until empty. Then there is an absolute constant $K$ such that every finite class $C$ of VC dimension $d \ge 1$ satisfies $\mathrm{RTD}(C) \le K d^2$ (one may take $K = 40$); and for every $d$ there are classes with $\mathrm{RTD}(C) \ge \lfloor 3d/2 \rfloor$.

## Expansion

It suffices to show that every finite class of VC dimension $d$ contains a concept with a teaching set of size $O(d^2)$, since removing concepts does not increase the VC dimension. Hu, Wu, Li and Wang prove this by a probabilistic and combinatorial argument on the class's restriction structure: they show that if every concept required a teaching set larger than $Kd^2$, one could find a large set shattered by $C$, using a refined analysis of the one-inclusion graph and of how concepts are distinguished by small sets, improving the earlier exponential bound $O(d2^d)$ of Moran, Shpilka, Wigderson and Yehudayoff. The lower bound uses explicit constructions.

Key unstated prerequisites needed before this node is ready for formalization:

- Teaching sets, minimum teaching dimension and recursive teaching dimension.
- Monotonicity of the VC dimension under taking subclasses.
- The combinatorial argument producing a concept with a teaching set of size $O(d^2)$.

## Depends on

- [Angluin's tell-tale characterization of identifiability in the limit](../../language-generation-in-the-limit/angluin-tell-tale-characterization.md)

## Proof depends on

- [Angluin's tell-tale characterization of identifiability in the limit](../../language-generation-in-the-limit/angluin-tell-tale-characterization.md)
- [Fundamental theorem of statistical learning (binary, 0-1 loss)](../../generalization-bounds-and-concentration/vc-and-natarajan-classes/fundamental-theorem-of-statistical-learning.md)

## Sources

- L. Hu, R. Wu, T. Li and L. Wang, "Quadratic upper bound for recursive teaching dimension of finite VC classes", Proceedings of the 2017 Conference on Learning Theory (COLT 2017), PMLR 65, [proceedings.mlr.press](https://proceedings.mlr.press/v65/hu17a.html) (main theorem).
