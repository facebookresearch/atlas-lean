# Lorentzian causal hierarchy of spacetimes

Causality conditions on a spacetime form a strict implication ladder from chronology up to global hyperbolicity, defined by causality together with compactness of all causal diamonds.

Let $(M, g)$ be a connected smooth time-oriented Lorentzian manifold of dimension $n \ge 2$ and signature $(-, +, \dots, +)$. Recall the standard causality conditions on $(M, g)$:

- **Chronological:** $p \notin I^+(p)$ for every $p \in M$ (no closed timelike curves).
- **Causal:** no closed causal curves exist.
- **Distinguishing:** $I^+(p) = I^+(q) \implies p = q$ and $I^-(p) = I^-(q) \implies p = q$.
- **Strongly causal:** every neighborhood $U$ of every $p \in M$ contains a neighborhood $V \subseteq U$ of $p$ that no causal curve intersects in more than one connected parameter interval.
- **Stably causal:** there exists a smooth Lorentzian metric $g' > g$ (wider light cones) that is causal; equivalently, $M$ admits a smooth time function $t : M \to \mathbb{R}$ strictly increasing along every future-directed causal curve.
- **Causally simple:** $(M, g)$ is causal and $J^\pm(p)$ is closed for every $p \in M$.
- **Globally hyperbolic:** $(M, g)$ is causal and every causal diamond $J^+(p) \cap J^-(q)$ is compact (Bernal–Sánchez 2007 refinement of Leray's strong causality plus compact diamonds).

**Theorem (Causal hierarchy).** On any smooth spacetime $(M, g)$, the strict chain of implications holds:

$$
\begin{aligned}
\text{globally hyperbolic} &\implies \text{causally simple} \implies \text{stably causal} \\
&\implies \text{strongly causal} \implies \text{distinguishing} \\
&\implies \text{causal} \implies \text{chronological},
\end{aligned}
$$

and no reverse implication holds in general (each gap is witnessed by explicit flat or conformally flat two- or three-dimensional Lorentzian counterexamples).

## Depends on

- [Chronological and causal futures and the push-up property](chronological-and-causal-futures.md)

## Proof depends on

- [Chronological and causal futures and the push-up property](chronological-and-causal-futures.md)

## Sources

- E. Minguzzi and M. Sánchez, "The causal hierarchy of spacetimes", in *Recent Developments in Pseudo-Riemannian Geometry*, ESI Lectures in Mathematics and Physics, EMS, 2008, pp. 299–358. https://doi.org/10.4171/051-1/9, §§3.1–3.11, Theorem 3.85 (complete causal hierarchy of spacetimes).
- A. N. Bernal and M. Sánchez, "Globally hyperbolic spacetimes can be defined as 'causal' instead of 'strongly causal'", *Classical and Quantum Gravity* 24 (2007), 745–749. https://doi.org/10.1088/0264-9381/24/3/N01, Theorem 3.2 (equivalence of causality plus compact causal diamonds with global hyperbolicity).
- S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge University Press, 1973. https://doi.org/10.1017/CBO9780511524646, Chapter 6, §6.4 (chronology, strong causality, stable causality, and global hyperbolicity).
- R. M. Wald, *General Relativity*, University of Chicago Press, 1984. https://doi.org/10.7208/chicago/9780226870373.001.0001, Chapter 8, §§8.2–8.3 (causality conditions and global hyperbolicity).
