# Desharnais–Edalat–Panangaden: bisimulation for labelled Markov processes

On analytic state spaces, probabilistic bisimilarity of a labelled Markov process is characterized by a modal logic with truth, binary conjunction and probabilistic diamonds only, with no negation and no infinitary conjunction.

**Theorem (Desharnais, Edalat and Panangaden, 2002).** Let $L$ be a countable set of labels. A *labelled Markov process* is a tuple $(S, \Sigma, (\tau_a)_{a \in L})$ where $S$ is an analytic space, $\Sigma$ is its Borel $\sigma$-algebra, and each $\tau_a : S \times \Sigma \to [0, 1]$ is a sub-probability kernel: $\tau_a(s, \cdot)$ is a measure of total mass at most $1$ for every $s$, and $s \mapsto \tau_a(s, A)$ is measurable for every $A \in \Sigma$. For an equivalence relation $R$ on $S$, a set $A \subseteq S$ is $R$-closed if it is a union of $R$-classes. A *bisimulation* is an equivalence relation $R$ on $S$ such that whenever $s \mathrel{R} t$, then $\tau_a(s, A) = \tau_a(t, A)$ for every $a \in L$ and every $R$-closed $A \in \Sigma$; states are *bisimilar* when some bisimulation relates them. The logic $\mathcal{L}$ has formulas

$$
\varphi ::= \top \mid \varphi \wedge \varphi \mid \langle a \rangle_q \varphi \qquad (a \in L,\ q \in \mathbb{Q} \cap [0, 1]),
$$

interpreted by $[\![\top]\!] = S$, $[\![\varphi \wedge \psi]\!] = [\![\varphi]\!] \cap [\![\psi]\!]$ and $[\![\langle a \rangle_q \varphi]\!] = \{ s \in S \mid \tau_a(s, [\![\varphi]\!]) > q \}$, each of which is a measurable set. Then two states are bisimilar if and only if they satisfy the same formulas of $\mathcal{L}$. Moreover, logical equivalence $\approx$ is itself the largest bisimulation, and the quotient $S/{\approx}$, with the $\sigma$-algebra of sets whose preimage under the quotient map $\pi$ is in $\Sigma$, is again an analytic space carrying kernels $\tau'_a$ that make $\pi$ a zigzag morphism: $\tau'_a(\pi(s), B) = \tau_a(s, \pi^{-1}(B))$ for every $s \in S$ and every measurable $B \subseteq S/{\approx}$.

## Expansion

The easy direction shows by induction on formulas that each $[\![\varphi]\!]$ is measurable and closed under every bisimulation, so bisimilar states satisfy the same formulas. For the converse, the countably many sets $[\![\varphi]\!]$ generate a countably generated sub-$\sigma$-algebra $\Sigma_{\mathcal{L}}$ of $\Sigma$ that separates exactly the $\approx$-classes. The quotient by $\approx$ is analytic as the image of an analytic space, and Blackwell's unique-structure theorem for analytic spaces identifies the $\approx$-closed Borel sets with $\Sigma_{\mathcal{L}}$. Since $\mathcal{L}$ is closed under conjunction, its denotations form a $\pi$-system, so two sub-probability measures that agree on all of them agree on $\Sigma_{\mathcal{L}}$; this is where neither negation nor infinitary conjunction is needed. Agreement on all $\langle a \rangle_q$ formulas with rational $q$ gives $\tau_a(s, [\![\varphi]\!]) = \tau_a(t, [\![\varphi]\!])$ whenever $s \approx t$, hence on every $\approx$-closed Borel set, so $\approx$ is a bisimulation, and the kernels descend to the quotient.

The source also treats bisimulation between two processes externally, by zigzag morphisms; the construction above produces the cospan from a process to its quotient. Turning cospans into spans of zigzag morphisms needs a separate semi-pullback theorem for analytic labelled Markov processes (Edalat), which is not part of this statement. The classical Hennessy–Milner theorem for image-finite discrete systems does not imply this result: the state space here is continuous and no finite-branching assumption is made.

Key unstated prerequisites needed before this node is ready for formalization:

- Analytic spaces: Borel images of analytic sets are analytic, and Blackwell's unique-structure theorem for countably generated separating sub-$\sigma$-algebras.
- Sub-probability kernels, and measurability of $s \mapsto \tau_a(s, A)$ for each measurable $A$.
- The $\pi$-$\lambda$ uniqueness theorem for finite measures agreeing on a $\pi$-system.
- The quotient construction on logically equivalent states and the zigzag condition on preimages.

## Depends on

- [Analytic sets](../../../MeasureTheory/measures/analytic-and-universal-measurability/analytic-set.md)

## Proof depends on

- [Analytic sets](../../../MeasureTheory/measures/analytic-and-universal-measurability/analytic-set.md)
- [Borel images and preimages of analytic sets](../../../MeasureTheory/measures/analytic-and-universal-measurability/borel-images-and-preimages-of-analytic-sets.md)
- [Analytic sets as continuous images of Polish spaces](../../../MeasureTheory/measures/analytic-and-universal-measurability/analytic-sets-as-continuous-images-of-polish-spaces.md)

## Sources

- J. Desharnais, A. Edalat and P. Panangaden, "Bisimulation for labelled Markov processes", Information and Computation 179(2) (2002), 163–193, [https://doi.org/10.1006/inco.2001.2962](https://doi.org/10.1006/inco.2001.2962) (the logical characterization theorem for bisimulation of labelled Markov processes on analytic spaces, and the construction of the maximal autobisimulation as a quotient).
