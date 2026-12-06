# Continuous motion planners and contractibility

A nonempty path-connected topological configuration space $X$ admits a single globally continuous motion planning algorithm $s : X \times X \to PX$ (mapping every pair $(a, b)$ to a continuous path from $a$ to $b$) if and only if $X$ is contractible.

Let $X$ be a nonempty path-connected topological space, let $PX = C([0, 1], X)$ denote the free path space equipped with the compact-open topology, and let $\pi : PX \to X \times X$ be the endpoint evaluation fibration $\pi(\gamma) = (\gamma(0), \gamma(1))$. A **global continuous motion planner** on $X$ is a continuous section $s : X \times X \to PX$ satisfying $\pi \circ s = \mathrm{id}_{X \times X}$ (that is, $s(a, b)(0) = a$ and $s(a, b)(1) = b$ for all $a, b \in X$).

**Theorem (Farber, 2003).** A nonempty path-connected space $X$ admits a global continuous motion planner $s : X \times X \to PX$ if and only if $X$ is contractible.

**Proof.** $(\Rightarrow)$ Suppose $s : X \times X \to PX$ is a continuous section of $\pi$, and fix a basepoint $x_0 \in X$. Define $H : X \times [0, 1] \to X$ by $H(x, t) = s(x, x_0)(t)$. By the exponential law for the compact-open topology on $[0, 1]$, $H$ is continuous, with $H(x, 0) = s(x, x_0)(0) = x$ and $H(x, 1) = s(x, x_0)(1) = x_0$ for every $x \in X$; hence $X$ is contractible. $(\Leftarrow)$ Conversely, suppose $H : X \times [0, 1] \to X$ is a contraction with $H(x, 0) = x$ and $H(x, 1) = x_0$. Define $s(a, b) \in PX$ by concatenating the path from $a$ to $x_0$ with the reversed path from $b$ to $x_0$:

$$
s(a, b)(t) = \begin{cases} H(a, 2t) & \text{if } 0 \le t \le \tfrac{1}{2}, \\ H(b, 2 - 2t) & \text{if } \tfrac{1}{2} \le t \le 1. \end{cases}
$$

Because both pieces agree at $t = 1/2$ (both equal $x_0$), the pasting lemma ensures $(a, b, t) \mapsto s(a, b)(t)$ is continuous, so $s : X \times X \to PX$ is a continuous global section of $\pi$.

## Depends on

- [Contractible space](../../../../Topology/algebraic-topology/homotopy-theory/contractibility-and-local-contractibility/contractible-space.md)
- [Path space in the compact-open topology](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md)

## Proof depends on

- [Contractible space](../../../../Topology/algebraic-topology/homotopy-theory/contractibility-and-local-contractibility/contractible-space.md)
- [Path space in the compact-open topology](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md)

## Background

- [Free configuration space](../configuration-spaces-for-motion-planning/c-free.md): robotic configuration-space manifold examples.

## Sources

- M. Farber, *Topological Complexity of Motion Planning*, Discrete & Computational Geometry 29(2) (2003), 211–221, [doi:10.1007/s00454-002-0760-9](https://doi.org/10.1007/s00454-002-0760-9), global continuous motion planners and contractibility.
- M. Farber, *Invitation to Topological Robotics*, Zurich Lectures in Advanced Mathematics, European Mathematical Society, 2008, [doi:10.4171/054](https://doi.org/10.4171/054), motion planning algorithms and contractible configuration spaces.
