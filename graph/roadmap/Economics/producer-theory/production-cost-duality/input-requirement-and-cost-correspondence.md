# Regular Input Requirement Sets and the Cost Correspondence

A technology with $n$ inputs and $m$ outputs can be described by the sets of input vectors that are able to produce each output vector. Its cost function and cost correspondence record the cheapest way of producing each output at given input prices.

## Definitions

Let $Y \subseteq \mathbb{R}^m_{+}$ be a set of output vectors.

- An **input requirement correspondence** on $Y$ assigns to each $y \in Y$ a set $L(y) \subseteq \mathbb{R}^n_{+}$, the input vectors that can produce $y$.
- $L$ is **regular** if, for all $y, y' \in Y$:

    1. $L(y)$ is nonempty, closed and convex;
    2. (free disposal of inputs) if $x \in L(y)$ and $x' \ge x$, then $x' \in L(y)$;
    3. (nestedness) if $y \le y'$, then $L(y') \subseteq L(y)$.

- The **cost function** of $L$ is defined for $y \in Y$ and input prices $w \in \mathbb{R}^n_{++}$ by

    $$C(y, w) = \min \lbrace w \cdot x : x \in L(y) \rbrace.$$

    The minimum is attained because $L(y)$ is closed and nonempty and, for $w \in \mathbb{R}^n_{++}$, the sets $\lbrace x \in \mathbb{R}^n_{+} : w \cdot x \le c \rbrace$ are compact.

- The **cost correspondence** (conditional input demand) is the set of cost-minimizing input vectors

    $$X^{\circ}(y, w) = \lbrace x \in L(y) : w \cdot x = C(y, w) \rbrace,$$

    which is nonempty, convex and compact.

For a single output produced by a production function $\Phi : \mathbb{R}^n_{+} \to \mathbb{R}$, the sets $L(y) = \lbrace x : \Phi(x) \ge y \rbrace$ form a regular correspondence on the outputs $y$ for which they are nonempty whenever $\Phi$ is upper semicontinuous, nondecreasing and quasiconcave; $C$ is then the [cost function](../cost-function/cost-fn.md) of $\Phi$.

## Depends on

- [Cost function](../cost-function/cost-fn.md)

## Sources

- W. E. Diewert, "Duality approaches to microeconomic theory", in *Handbook of Mathematical Economics*, Vol. 2, Ch. 12, pp. 535–599, 1982, [doi:10.1016/s1573-4382(82)02007-4](https://doi.org/10.1016/s1573-4382(82)02007-4).
- Ronald W. Shephard, *Theory of Cost and Production Functions*, Princeton University Press, 1970.
