# Attractor filtration of an ordered Morse decomposition

The attractors built from the downward-closed sets of Morse sets form a finite lattice of attractors, and the Morse sets of an isolated invariant set are exactly the intersections of an attractor with the dual repeller of a smaller attractor.

Let $\varphi : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ be a flow, let $S$ be an isolated invariant set of $\varphi$, and let $\mathcal{M} = \{M(p) : p \in P\}$ be an ordered Morse decomposition of $S$ with admissible order $<$, as in [Morse decomposition of an isolated invariant set](morse-decomposition.md); attractors in $S$ and dual repellers are as in [Attractor–repeller pair of an isolated invariant set](attractor-repeller-pair.md), and $A^*$ denotes the dual repeller of an attractor $A$ in $S$.

- A subset $I \subseteq P$ is an *interval* if $p, p' \in I$ and $p < p'' < p'$ imply $p'' \in I$, and an *attracting interval* if $p \in I$ and $p' < p$ imply $p' \in I$.
- For $p, p' \in P$ let $C(p,p') = \{x \in S : \alpha(x) \subseteq M(p) \text{ and } \omega(x) \subseteq M(p')\}$, the points on connecting orbits from $M(p)$ to $M(p')$; in particular $C(p,p) = M(p)$.
- For an interval $I$, the *amalgamated Morse set* is

$$M(I) = \bigcup_{p, p' \in I} C(p,p').$$

- An *attractor filtration* in $S$ is a finite set $\mathcal{A}$ of attractors in $S$ with $\varnothing \in \mathcal{A}$ and $S \in \mathcal{A}$, such that $A \cap A' \in \mathcal{A}$ and $A \cup A' \in \mathcal{A}$ whenever $A, A' \in \mathcal{A}$.

**Theorem.**

1. For every interval $I \subseteq P$, the set $M(I)$ is a compact invariant set and a Morse set of $S$.
2. If $I$ is an attracting interval, then $I^* = P \setminus I$ is an interval, $M(I)$ is an attractor in $S$, and $(M(I), M(I^*))$ is an attractor–repeller pair decomposition of $S$.
3. The set $\mathcal{A}(\mathcal{M}) = \{M(I) : I \subseteq P \text{ an attracting interval}\}$ is an attractor filtration in $S$.
4. A subset $M \subseteq S$ is a Morse set of $S$ if and only if $M = A' \cap A^*$ for some attractors $A \subseteq A'$ in $S$; in that case $\{A, M, A'^*\}$ is a Morse decomposition of $S$.

## Remarks

The source's claims beyond the statement above. Moeckel (§1, p. 232) also explains how to recover the ordered Morse decomposition from its attractor filtration: the Morse sets are the sets $A' \cap A^*$ for attractors $A \subsetneq A'$ of the filtration with no attractor of the filtration strictly between them, and $M(p) \le M(p')$ exactly when every attractor of the filtration that contains $M(p')$ also contains $M(p)$; stronger orders give smaller filtrations. The filtration is a set of attractors without labels, so it keeps no trace of labels $p$ with $M(p) = \varnothing$; the recovery concerns the nonempty Morse sets. Combining Morse sets that do not form an interval can destroy compactness or the no-cycle condition (§1, pp. 230–231). The source attributes the amalgamation results to R. Franzosa (Trans. AMS 298 (1986)).

## Depends on

- [Morse decomposition of an isolated invariant set](morse-decomposition.md)
- [Attractor–repeller pair of an isolated invariant set](attractor-repeller-pair.md)

## Proof depends on

- [Attractor–repeller decomposition and its Lyapunov function](attractor-repeller-decomposition.md)

## Sources

- R. Moeckel, "Morse decompositions and connection matrices", Ergodic Theory and Dynamical Systems 8* (1988), 227–249, §1, pp. 230–232 (intervals, connecting-orbit sets, amalgamated Morse sets and their compactness, attracting intervals and attractor–repeller pairs, attractor filtrations, Morse sets as intersections of attractors and repellers), <https://doi.org/10.1017/S0143385700009445>.
