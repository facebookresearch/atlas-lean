# Inverting Lüroth itineraries and measuring their entropy

On $(0,1]$ the Lüroth digit $d$ labels an increasing affine branch. Write $k=d-1$ for the branch number, and $\lambda$ for length. The joint digit law describes the image of length on sequences. To carry entropy back to the interval, one needs a way back from sequences to points. Which end of each branch belongs to it matters even for the name of $1$.

## Expansion

1. For a finite or countable partition of a unit interval into at least two positive-length intervals, let $a_j$ be the branch lengths and suppose each branch of $F$ is an increasing affine bijection onto the whole interval with matching half-open ends. For a cylinder $C$ specified by $r\ge 1$ successive branch indices $j_1,\ldots,j_r$, establish $\lambda(C)=\prod_{i=1}^r a_{j_i}$ and that $F^r$ maps $C$ onto the unit interval with slope $1/\lambda(C)$, where $\lambda$ is length. This gives $\lambda(C\cap F^{-r}A)=\lambda(C)\lambda(A)$ for Borel $A$. Sum at depth one to obtain invariance and use it to extend the identity to every $n\ge r$. Show that the mesh is at most $(\sup_j a_j)^r$ with $\sup_j a_j<1$, so the cylinders generate the Borel sets. Apply generating-algebra approximation, replacing algebra elements by finite unions of cylinders in measure: at a common depth, a finite Boolean combination of cylinders is a union of at most countably many cylinders and can be truncated. Bound the error in both the correlation and the product of masses by the measure of the symmetric difference, and conclude mixing.
2. On $(0,1]$, give the inverse $u_k(t)=(k+t)/(k(k+1))$ of the branch on $I_k=(1/(k+1),1/k]$ for $k\ge 1$. For each infinite word $(k_i)_{i\ge 1}$, apply successive inverse prefixes to $[0,1]$; the images are nested and their diameters at depth $r$ are at most $2^{-r}$. For each suffix starting at $i$, show that its limit satisfies $x_i=u_{k_i}(x_{i+1})$ and $x_i\ge 1/(k_i+1)>0$. Positivity of every next suffix excludes the open left endpoint at every stage. Prove that this gives the unique point with the prescribed itinerary and that the inverse is Borel as a limit of finite-prefix functions. Verify that $1/k$ maps to $1$, whose canonical digits are all $2$ and whose branch labels are therefore all $1$. Zero is outside the domain.
3. Use the existing cylinder masses and joint digit law after subtracting one from each canonical digit; the resulting independent branch labels have probabilities $p_k=1/(k(k+1))$. Verify that the itinerary map intertwines the interval map with the left shift and use the Borel inverse from step 2 to obtain a measured isomorphism. Transfer mixing from the product shift. Check separately that the point mass $\delta_1$ is an invariant probability distinct from length.
4. For each integer $N\ge 1$, form the finite partition $P_N$ that records $1,\ldots,N$ separately and all larger labels as one. Compute the tail probability $R_N=1/(N+1)$ and prove that applying this recoding coordinatewise preserves independence. Thus the entropy of $r\ge 1$ observations is $r$ times the rate $\sum_{k=1}^N p_k\ln(1/p_k)+R_N\ln(1/R_N)$.
5. Show that the finite forward joins of the $P_N$ recover every cylinder and choose a refining sequence of such joins that generates the Borel sets. Use approximation at a common join to approximate the labels of an arbitrary finite partition $Q$ in measure; conditional entropy exhaustion gives $H_\lambda(Q\mid J)$ arbitrarily small for sufficiently fine joins $J$. Apply the rate comparison $h_\lambda(F,Q)\le h_\lambda(F,J)+H_\lambda(Q\mid J)$ and the time-join equality $h_\lambda(F,J)=h_\lambda(F,P_N)$, then take the supremum over $Q$. Combine the resulting upper bound with the lower bound from the rates of $P_N$. As $N$ tends to infinity, the tail-label term vanishes and the series $\sum_{k\ge 1}\ln(k(k+1))/(k(k+1))$ converges by comparison with $(\ln k)/k^2$ for $k\ge 2$. This finite value is specific to length. Transport uniform independent words on the first $m$ symbols for each $m\ge 1$ through the inverse coding and use entropy invariance and the finite Bernoulli formula to obtain invariant interval probabilities of entropy $\ln m$. Their entropies show that the supremum over invariant probabilities is $+\infty$.

## Depends on

- [Lüroth map](../../../NumberTheory/continued-fractions-expansions/part-01/l-roth-series/luroth-map.md)
- [Orbit digit sequence](../../../NumberTheory/continued-fractions-expansions/part-01/l-roth-series/luroth-digit-seq.md)
- [Lengths of Lüroth cylinders](../../../NumberTheory/continued-fractions-expansions/part-01/l-roth-series/volume-luroth-cylinder.md)
- [Joint distribution of Lüroth digits](../../../NumberTheory/continued-fractions-expansions/part-01/l-roth-series/measure-preserving-digit-seq.md)
- [Kolmogorov–Sinai entropy as an extended supremum](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy.md)

## Proof depends on


- [Mixing of a product shift](../../ergodic-theory/mixing/is-mixing-shift.md)
- [Entropy under measured isomorphism](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy-eq-of-is-isomorphic-mod0.md)
- [Entropy of a finite Bernoulli scheme](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy-bernoulli-shift.md)
- [Conditional entropy of finite labels](../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/finite-conditional-entropy.md), using natural logarithms here.
- [Approximation in measure by a generating algebra](generating-algebra-approximation.md)
- [Conditional entropy vanishes along refining generators](conditional-entropy-exhaustion.md)
- [Rokhlin's inequality for the entropy relative to a partition](../../ergodic-theory/entropy-of-factors-and-processes/pinsker-factor/entropy-of-finite-partitions/rokhlin-inequality.md)
- [A finite time join preserves the partition entropy rate](time-join-preserves-entropy-rate.md)
- [The Lüroth digits of 1](../../../NumberTheory/continued-fractions-expansions/part-01/l-roth-series/luroth-digit-seq-one.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27, E.54, p. 167 and solution pp. 175–178. The inverse uses the residual point of each suffix, not just the diameter of a half-open cylinder.
- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), E.11.63 I, pp. 115, 120 (full affine branches); Lemmas 9.8–9.9 and Proposition 9.14, pp. 87–90 (finite partition approximation and entropy bounds).
