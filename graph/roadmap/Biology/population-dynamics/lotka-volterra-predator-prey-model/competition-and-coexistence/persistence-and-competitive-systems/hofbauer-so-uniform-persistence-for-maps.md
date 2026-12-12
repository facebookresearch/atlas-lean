# Hofbauer-So uniform persistence and repellor theorem for maps

For a continuous map with a compact global attractor, a compact forward-invariant extinction set is a uniform repellor exactly when it is isolated and its stable set lies inside it.

Let $X$ be a locally compact metric space, $f : X \to X$ continuous with a compact global attractor, and $M \subseteq X$ compact with $f(M) \subseteq M$; write $W^s(M) = \{x : \operatorname{dist}(f^n(x), M) \to 0\}$.

**Theorem (Hofbauer and So, 1989).** $M$ is a uniform repellor, that is, there is $\varepsilon > 0$ with $\liminf_{n \to \infty} \operatorname{dist}(f^n(x), M) \ge \varepsilon$ for every $x \in X \setminus M$, if and only if $M$ is isolated and $W^s(M) \subseteq M$:

$$
M \ \text{uniform repellor} \iff M \ \text{isolated and } W^s(M) \subseteq M.
$$

Combined with an acyclic Morse covering of the dynamics on $M$, this gives uniform persistence of discrete-time population models.

## Depends on

None.

## Proof depends on

- [Local stable and unstable sets at a hyperbolic fixed point](../../../../../Dynamics/smooth-dynamics/stable-manifold-theorem/stable-unstable-manifolds-exist.md)
- [Lyapunov's direct method and Lyapunov's instability theorem](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Discrete semidynamical systems, global attractors and isolated invariant sets.
2. The discrete Butler–McGehee lemma for omega-limit sets of maps.
3. Proof of the equivalence and the acyclic-covering corollary for discrete population models.

## Sources

- [J. Hofbauer and J. W.-H. So, *Uniform persistence and repellors for maps*, Proc. Amer. Math. Soc. 107 (1989), 1137-1142](https://doi.org/10.1090/s0002-9939-1989-0984816-4)
