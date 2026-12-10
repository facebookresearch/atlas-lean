# Inverting Lüroth itineraries and measuring their entropy

On $(0,1]$ the Lüroth digit $d$ labels an increasing affine branch. Write $k=d-1$ for the branch number, and $\lambda$ for length. The joint digit law describes the image of length on sequences. To carry entropy back to the interval, one needs a way back from sequences to points. Which end of each branch belongs to it matters even for the name of $1$.

## Expansion

1. For a finite or countable partition of a unit interval into at least two intervals of positive lengths $a_j$, suppose an increasing affine map $F$ carries each branch bijectively onto the whole interval (with matching half-open ends). On a cylinder $C$ of $r$ successive branches, $F^r$ rescales length by $1/\lambda(C)$, where $\lambda(C)=\prod_{i=1}^r a_{j_i}$. Hence $\lambda(C\cap F^{-r}A)=\lambda(C)\lambda(A)$ for Borel $A$. Summing at depth one gives invariance, so the same identity holds at all times $n\ge r$ in place of $r$ in the preimage. The mesh is at most $(\sup_j a_j)^r$ with $\sup_j a_j<1$. Finite unions of cylinders approximate Borel events in measure, and replacing an event by an approximant costs at most their symmetric difference in either correlation. Thus $F$ mixes for length.
2. For the Lüroth branch $I_k=(1/(k+1),1/k]$, $k\ge1$, the inverse is $u_k(t)=(k+t)/(k(k+1))$, $0<t\le1$. For an infinite word form the nested closed images of $[0,1]$ under its successive inverse prefixes; their diameters are at most $2^{-r}$. Write $x_i$ for the limit starting at position $i$. Then $x_i=u_{k_i}(x_{i+1})$ and $x_i\ge1/(k_i+1)>0$ for **every** $i$. Thus $x_{i+1}>0$ excludes the open end of $I_{k_i}$, even after any finite prefix. Every word gives exactly one genuine itinerary; $1/k$ maps to $1$, whose name is constantly $k=1$. The inverse is Borel, being a limit of functions of finite prefixes. Zero is not in this interval.
3. Subtract one from each canonical digit of the Lüroth sequence. Its joint law under $\lambda$ is the product with weights $p_k=1/(k(k+1))$; its finite cylinders have the corresponding product masses. Reading successive iterates commutes with the shift, and (2) supplies a Borel inverse. This identifies the two measured systems, so in particular the Lüroth map mixes for $\lambda$. It does not have just one invariant probability: $\delta_1$ is another.
4. Observe $1,\ldots,N$ separately and all $k>N$ by one label. For length this finite partition $P_N$ has rate $\sum_{k\le N}p_k\ln(1/p_k)+R_N\ln(1/R_N)$ with $R_N=1/(N+1)$: the recoded observations remain independent, so their length-$r$ entropy is $r$ times the displayed sum.
5. The KS entropy for length is $\sum_{k\ge1}\ln(k(k+1))/(k(k+1))<\infty$. Indeed the finite time joins of the increasing $P_N$ recover all cylinders. Given a finite partition $Q$, approximate its atom labels in measure by a partition measurable in one such join $J$ of length $r$; then $H(Q\mid J)$ is arbitrarily small by continuity of finite label entropy. The block chain rule gives $h(Q)\le h(J)+H(Q\mid J)$ and $h(J)=h(P_N)$ since a block for $J$ adds only $r-1$ observations. Supremising gives the limit of (4); the tail-label term vanishes and the series converges by comparison with $(\ln k)/k^2$. This is not an upper bound for other invariant laws. Uniform independent words on the first $m$ symbols transport to interval laws of entropy $\ln m$; the supremum over invariant laws is $+\infty$ in extended entropy.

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

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27, E.54, p. 167 and solution pp. 175–178. The inverse uses the residual point of each suffix, not just the diameter of a half-open cylinder.
- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), E.11.63 I, pp. 115, 120 (full affine branches); Lemmas 9.8–9.9 and Proposition 9.14, pp. 87–90 (finite partition approximation and entropy bounds).
