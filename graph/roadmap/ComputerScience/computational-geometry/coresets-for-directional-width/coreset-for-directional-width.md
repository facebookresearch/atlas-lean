# Coreset for directional width

Let $d \ge 0$ and let $P$ be a finite set of points in $\mathbb{R}^d$, with the Euclidean inner product $p \cdot u$. For a nonempty finite set $Q$ and a vector $u$, the *directional width* of $Q$ in direction $u$ is

$$W_Q(u) = \max_{q \in Q} (q \cdot u) - \min_{q \in Q} (q \cdot u);$$

for a unit vector $u$ it is the distance between the two hyperplanes orthogonal to $u$ that sandwich $Q$. For a real number $\varepsilon$, a subset $C \subseteq P$ is an *$\varepsilon$-coreset for directional width* of $P$ if $0 < \varepsilon < 1$, $C$ is nonempty (so $P$ is nonempty too) and $W_C(u) \ge (1 - \varepsilon) W_P(u)$ for every unit vector $u$. For $d = 0$ there is no unit vector, and the last condition holds vacuously.

## Sources

- D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland, Spring 2020, <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>: Lecture 25, "Directional Width and Coresets": the directional width $W_P(u)$ and the definition of an $\varepsilon$-coreset for directional width
