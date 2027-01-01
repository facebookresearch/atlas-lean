# Regular input requirement sets and the cost correspondence

Let $Y \subseteq \mathbb{R}^m_{+}$ be a set of output vectors, and consider technologies with $n$ inputs.

- An **input requirement correspondence** on $Y$ assigns to each $y \in Y$ a set $L(y) \subseteq \mathbb{R}^n_{+}$, the input vectors that can produce $y$.
- $L$ is **regular** if, for all $y, y' \in Y$:

    1. $L(y)$ is nonempty, closed and convex;
    2. (free disposal of inputs) if $x \in L(y)$ and $x' \ge x$, then $x' \in L(y)$;
    3. (nestedness) if $y \le y'$, then $L(y') \subseteq L(y)$.

- The **cost function** of a regular $L$ is defined for $y \in Y$ and input prices $w \in \mathbb{R}^n_{++}$ by

    $$C(y, w) = \min \lbrace w \cdot x : x \in L(y) \rbrace.$$

    The minimum is attained because $L(y)$ is closed and nonempty and, for $w \in \mathbb{R}^n_{++}$, the sets $\lbrace x \in \mathbb{R}^n_{+} : w \cdot x \le c \rbrace$ are compact.

- The **cost correspondence** (conditional input demand) of a regular $L$ is the set of cost-minimizing input vectors

    $$X^{\circ}(y, w) = \lbrace x \in L(y) : w \cdot x = C(y, w) \rbrace,$$

    which is nonempty, convex and compact.

## Remarks

For a single output produced by a production function $\Phi : \mathbb{R}^n_{+} \to \mathbb{R}$, the sets $L(y) = \lbrace x : \Phi(x) \ge y \rbrace$ form a regular correspondence on the outputs $y$ for which they are nonempty whenever $\Phi$ is upper semicontinuous, nondecreasing and quasiconcave; $C$ is then the [cost function](../cost-function/cost-fn.md) of $\Phi$.

## Depends on

- [Cost function](../cost-function/cost-fn.md)

## Sources

- W. E. Diewert, "Duality approaches to microeconomic theory", Ch. 12 of *Handbook of Mathematical Economics*, Vol. 2, 1982, pp. 535–599, [doi:10.1016/s1573-4382(82)02007-4](https://doi.org/10.1016/s1573-4382(82)02007-4), pp. 537–545 (duality between cost and production functions).
- Ronald W. Shephard, *Theory of Cost and Production Functions*, Princeton University Press, 1970, Ch. 9 (production correspondences, pp. 178–222).
- Andreu Mas-Colell, Michael D. Whinston and Jerry R. Green, *Microeconomic Theory*, Oxford University Press, 1995, Section 5.C, Proposition 5.C.2 (pp. 140–141).
