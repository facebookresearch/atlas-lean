# Under richness, independence characterizes the Luce rule

Let $S$ be a nonempty set and $\mathcal A$ the collection of finite subsets of $S$, with $\mathcal A_+ = \mathcal A \setminus \{\emptyset\}$; write $AB = A \cup B$. A *random choice rule* is a function $\rho : \mathcal A \times \mathcal A_+ \to [0, 1]$ such that for each $A \in \mathcal A_+$, $\rho(\cdot, A)$ is additive and $\rho(A, A) = 1$; write $\rho_s(A) = \rho(\{s\}, A)$. Consider:

- *Independence*: for all $A, B \in \mathcal A$ and $C, D \in \mathcal A_+$ with $AB \cap CD = \emptyset$, $\rho(A, AC) \ge \rho(B, BC)$ implies $\rho(A, AD) \ge \rho(B, BD)$.
- *Richness*: for every $A \in \mathcal A_+$, every $C \in \mathcal A$ and every $\delta \in (0, 1)$ there is $B \in \mathcal A$ with $B \cap C = \emptyset$ and $\rho(A, AB) = \delta$.

$\rho$ is a *Luce rule* when there is a function $v : S \to (0, \infty)$, extended additively by $v(A) = \sum_{s \in A} v(s)$, with $\rho_s(A) = v(s)/v(A)$ whenever $s \in A \in \mathcal A_+$.

**Theorem.** A random choice rule that satisfies richness satisfies independence if and only if it is a Luce rule. Two values $v, \hat v$ represent the same Luce rule if and only if $\hat v = \alpha v$ for some $\alpha > 0$.

## Depends on

None.

## Proof depends on

- [The rationals are dense in each completion](../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/places-and-completions-of-the-rationals/dense-range-embedding.md) (at the infinite place)
- [Completed field at a rational place](../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/places-and-completions-of-the-rationals/completed-field.md) (the completion at the infinite place is $\mathbb R$ with its usual absolute value)
- [Embedding of the rationals into a completion](../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/places-and-completions-of-the-rationals/embedding.md) (at the infinite place the embedding sends each rational to itself as a real number)

## Sources

- F. Gul, P. Natenzon and W. Pesendorfer, "Random choice as behavioral optimization", *Econometrica* 82(5) (2014), 1873–1912, <https://doi.org/10.3982/ECTA10621>, Section 2: proper collections, with the collection of all finite subsets of $S$ given as an example; random choice rules (rcr); independence; Luce values and Luce rules (ℓ); richness; Theorem 1; and the remark after it on when two Luce values represent the same rule. The source states Theorem 1 for any proper collection; this page states it for the finite subsets of $S$. The appendix proof of Theorem 1 (Section A.2, Lemmas A.1–A.15, read in full) uses only richness and independence: stochastic preference is a complete preorder, test sequences give equal-probability splits, a value is built from choice odds against a fixed set, and the Luce formula holds first for rational and then, by approximation, for all values. The approximation step (Lemma A.15) chooses rationals $r_1 < \bar v(A)$ and $r_2 > \bar v(B)$ with $r_1/(r_1 + r_2)$ arbitrarily close to a given real ratio, which uses that $\mathbb Q$ is dense in $\mathbb R$: the density page below at the infinite place, where the completion is $\mathbb R$ and the embedding is the inclusion of $\mathbb Q$ in $\mathbb R$; no other outside result is used.
