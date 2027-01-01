# Finite clocks and powers of a transformation

A finite observation of a probability-preserving map $T$ is a factor if the next observed value is a function of the current one: $qT=Rq$ a.e., and the law of the observation is $q_*\mu$. Use the discrete σ-algebra and discard states of zero mass. Call the factor nontrivial if at least two states remain. Such factors detect whether **every** positive power of $T$ is ergodic, not whether $T$ has any nonconstant eigenfunction at all.

## Expansion


- A stationary map on the positive-mass states of a finite factor permutes those states. If $T$ is ergodic, they form one cycle of equal masses. A cycle of length $d>1$ supplies a nonconstant eigenfunction whose eigenvalue has exact order $d$ by reading its phase around the cycle; conversely on an ergodic system $h\circ T=\lambda h$ with $h\ne0$ in complex $L^2$ and $\lambda$ of order $d>1$ gives such a clock by scaling the constant $h^d$ to one.
- A probability-preserving $T$ is totally ergodic if and only if it has no nontrivial finite factor. If $T^n$ has an invariant event $A$ modulo null sets with $0<\mu(A)<1$, record the $n$ bits $1_A(T^ix)$ for $0\le i<n$: time acts by cyclic permutation and the observation has at least two values of positive mass. In the opposite direction some power fixes the whole finite support. For $n=1$ the obstruction is an identity factor, not necessarily a transitive cycle.
- For irrational $\alpha$, rotation on $\mathbb R/\mathbb Z$ with Haar law is totally ergodic, but $x\mapsto\exp(2\pi i x)$ is a nonconstant eigenfunction. Adjoining the uniform two-state flip yields $(x,j)\mapsto(x+\alpha,j+1\bmod 2)$: the square is ergodic within each slice and the first iterate exchanges the slices, so the product is ergodic but not totally ergodic.
- Weak mixing, meaning $N^{-1}\sum_{k<N}|\mu(B\cap T^{-k}C)-\mu(B)\mu(C)|\to0$ for all measurable $B,C$ (no inverse map required), implies total ergodicity. An event fixed modulo null sets by $T^n$ contributes $\mu(A)(1-\mu(A))$ at all multiples of $n$, a set of positive density. For the irrational rotation take $B=C=[0,1/2)$: whenever $k\alpha$ lies within $1/8$ of an integer the overlap exceeds $3/8$, whereas $\mu(B)^2=1/4$. These lags have positive density by equidistribution, so total ergodicity does not imply weak mixing.

Paulin’s correction to E.20(1), p. 78, gives the coprimality test for ergodic powers of a uniform clock. The correction to E.20(2), p. 79, starts the cyclic-factor construction by showing, for ergodic $T$, that the visit count over the first $n$ iterates is almost surely constant for an event invariant under the first nonergodic power $T^n$. The version for events invariant only almost everywhere, stated on the linked page, is a consequence. Ergodicity is needed: for the identity on two equally likely points the first nonergodic power is $1$, and the visit count of one point is not constant. These two lemmas do not cover the stationary-permutation argument, the coding of invariant events for arbitrary powers (including $n=1$), the root-of-unity eigenfunction correspondence, or the weak-mixing comparison.

## Depends on

- [Power-invariant events and the rational Kronecker factor](../multiple-ergodic-averages-and-recurrence/rat-kronecker.md)
- [The absolute-correlation condition for weak mixing](../genericity-of-weak-mixing/is-weakly-mixing.md)

## Proof depends on

- [Invariant functions are constant in an ergodic system](../ergodic-structure/pre-ergodic-iff-forall-invariant-ae-cons.md)
- [Invariant probabilities of rotations](common-laws-and-uniform-averages.md)
- [Equidistribution of circle phases tested by characters](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/weyl-criterion.md)
- [Ergodic powers of a finite cyclic shift](ergodic-powers-of-a-finite-cyclic-shift.md)
- [Visit counts at the first nonergodic power](visit-counts-at-the-first-nonergodic-power.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), M2, 2026–27, E.20(1–2), p. 70 and pp. 78–79; E.49(1–3), p. 164 and pp. 170–171; Cor. 4.7, p. 107 (frequency of the near-return lags of the rotation). The finite factor can be formed directly from the translates of one power-invariant event; invertibility on the original space is unnecessary.
- Paris-Saclay M2, [TD 2](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD2_TheoErg2024_en.pdf), 2024–25, ex. 4(1–2), p. 1.
