# Topological entropy

- [Topological entropy of a self-map of a compact space](topological-entropy.md)
- [Topological entropy does not depend on the compatible uniformity](cover-entropy-eq-topological-entropy.md)

- [A noninvertible C¹ map with zero entropy and homological growth, as a statement](c1-self-map-with-zero-entropy-and-homological-growth.md)

## Counting orbit names and measuring their information

Let $T:X\to X$ be continuous on a nonempty compact metric space. Given a finite open cover $U$, observe it at times $0,\ldots,n-1$: the joined cover $U^n=\bigvee_{j=0}^{n-1}T^{-j}U$ describes length-$n$ orbit segments. Topological entropy is the supremum over $U$ of $\lim_n n^{-1}\log N(U^n)$, where $N$ is the least subcover size. For an invariant Borel probability $\mu$, [Kolmogorov–Sinai entropy](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy.md) instead takes the supremum of the information rates over finite measurable partitions. The variational principle relates the two:

$$
h_{\rm top}(T)=\sup_{\mu:\,T_*\mu=\mu} h_\mu(T).
$$

Neither invertibility nor surjectivity is needed. For the upper bound on $h_\mu(T)$, Benoist and Paulin approximate partition atoms from within by compact sets and count the possible names in a member of the resulting cover. Applying the bound to powers of $T$ removes the constant error in the rate. In the other direction, at a fixed scale they take uniform laws on largest separated sets at lengths realising the upper growth rate and average their forward images. A weak limit is invariant. A partition of smaller mesh with boundary null for that limit distinguishes the separated points; averaging the block estimates over their starting offsets bounds the growth rate by its measure entropy. The law may depend on the scale: a supremum need not be attained.

## What a finite window detects

Suppose some $c>0$ separates each distinct pair: at some allowed time their images are more than $c$ apart. Use forward times for a positively expansive map, or integer times for an expansive homeomorphism. For every $\eta>0$, the pairs initially at least $\eta$ apart form a compact set. Finitely many of the open separation tests therefore suffice: the times lie in $[0,m]$ or $[-m,m]$, respectively. For a finite open cover of mesh less than $c$, sharing a cover name on that window forces initial distance less than $\eta$. Its window joins thus refine any prescribed open cover. Sliding the window along an $n$-step orbit costs only $m$ or $2m$ extra observations, so this one cover computes $h_{\rm top}(T)$. Equivalently, the upper growth rate of the largest sets separated during the first $n$ steps already gives the entropy at every sufficiently small fixed radius. This is a topological generator, not a measurable generator modulo a law.

Why forward time matters (E.10.50). Suppose a homeomorphism has an open cover whose *forward* joins have mesh tending to zero. Choose $c$ below a Lebesgue radius of the cover. Two points staying within $c$ at all forward times share arbitrarily fine names, so they coincide. Since $T$ is injective, each pair initially at least $c$ apart separates even after time zero. Compactness gives a single $k$ such that closeness within $c$ at times $1,\ldots,k$ forces closeness within $c$ at time zero. Apply this implication backwards: closeness on the last $k$ sites of a segment controls every earlier site. Cover $X$ by $M$ sets of diameter less than $c$ for the metric $d_k(x,y)=\max_{0\le j< k}d(T^jx,T^jy)$. Pull this cover back to the last $k$ sites. In any finite sample, take a segment long enough to separate every pair; each pulled-back member then contains at most one sample point. Every finite sample has at most $M$ points, hence $X$ is finite. This argument does not apply to a merely two-sided expansive homeomorphism.

## Sources

Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=97), §§10.2–10.5, pp. 97–101 (open covers, expansive scales and both proofs of Theorem 10.11); [E.10.50 and its indication](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=102), pp. 102–104. See also E. Coven and M. Keane, [*Every compact metric space that supports a positively expansive homeomorphism is finite*](https://arxiv.org/abs/math/0608257), for the terminal-window argument.

External formal proofs in Tau Ceti: [the pressure principle and its zero-potential entropy corollary](https://github.com/TauCetiProject/TauCeti/blob/6369daa1b8fea0b74f29e0a0452db56a77418f75/TauCeti/Dynamics/Ergodic/MeasureEntropy/Pressure/Variational.lean#L80-L97), [finite observation windows](https://github.com/TauCetiProject/TauCeti/blob/6369daa1b8fea0b74f29e0a0452db56a77418f75/TauCeti/Dynamics/Expansive/FiniteWindow.lean#L72-L95) and [entropy at a fixed scale](https://github.com/TauCetiProject/TauCeti/blob/6369daa1b8fea0b74f29e0a0452db56a77418f75/TauCeti/Dynamics/Expansive/Entropy.lean#L54-L101). The last result uses disjoint closed dynamical balls rather than the book's separated centres; the counts compare after shrinking the radius, not by equality at the endpoint.
