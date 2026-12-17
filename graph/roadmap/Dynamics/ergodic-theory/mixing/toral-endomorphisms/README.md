# Toral endomorphisms

An integer matrix with nonzero determinant acts on the torus by multiplication modulo the integer lattice. Its transpose moves Fourier frequencies forwards; averaging over its inverse fibres moves observables backwards. For iterates of one expanding map, the fibre average estimates the space mean. For a sequence of maps of the two-torus, the mixing test asks whether a fixed pair of frequencies can keep meeting.

- [Haar measure and fibres of a toral endomorphism](haar-measure-and-fibres-of-a-toral-endomorphism.md)
- [Mixing criterion for toral endomorphisms](mixing-criterion-for-toral-endomorphisms.md)
- [Haar correlations and inverse-fibre averages](haar-correlations-and-inverse-fibres.md)
- [Mixing for a sequence of toral endomorphisms](mixing-along-matrix-sequences.md)
- [Mixing along a sequence on the two-torus](mixing-for-toral-sequences.md)
- [Finite Fourier collisions characterize toral sequence mixing](finite-fourier-collisions.md)
- [Integral shear form for a fixed frequency collision](fixed-frequency-shear-form.md)
- [Repetition and rational affine rays obstruct toral mixing](nonmixing-affine-rays.md)

## Which invariant law has the most entropy?

Let $T[x]=[Ax]$ on $X=\mathbb R^d/\mathbb Z^d$, where $A\in\mathrm{GL}(d,\mathbb Z)$ has no eigenvalue of modulus one. Write $m$ for Haar probability and $E^s,E^u$ for the real stable and unstable subspaces, formed using generalised eigenspaces. The map preserves volume on the torus, but its unstable part expands volume by $J=|\det(A|_{E^u})|$ per step. In natural logarithms,

$$
h_{\rm top}(T)=h_m(T)=\log J=\sum_{|\lambda|>1}\log|\lambda|.
$$

Each complex eigenvalue is counted with its algebraic multiplicity. The determinant of the whole matrix has modulus one and is not the determinant in this formula. Haar is the **only** invariant Borel probability with this entropy. The value and the uniqueness have different proofs.

### The volume of an orbit ball

Use a maximum norm on $E^s\oplus E^u$ in which both $A_s=A|_{E^s}$ and $A_u^{-1}=(A|_{E^u})^{-1}$ contract. Such norms need no diagonalisation: for a block $L$ with spectral radius less than $a<1$, use $\sup_{k\ge0}a^{-k}|L^kv|$, finite by the spectral radius formula. Give the torus the quotient distance. Let $\ell$ be the shortest nonzero lattice length and take $r>0$ with $2r<\ell$ and $(1+\|A\|)r<\ell$. The open ball $B_n(x,r)$ for the distance $d_n(x,y)=\max_{0\le j<n}d(T^jx,T^jy)$ records $n\ge1$ observations.

For $y$ in this ball, each displacement $T^jy-T^jx$ has a unique lift $v_j$ of norm less than $r$. The lattice vector $Av_j-v_{j+1}$ has norm less than $\ell$, so it vanishes. The stable constraint is strongest at time zero and the unstable constraint at time $n-1$. Conversely those two constraints suffice at every intermediate time. Thus the ball is the translate of the injective projection of $B_s(r)\times A_u^{-(n-1)}B_u(r)$, where the two factors before rescaling are open norm balls. In Lebesgue measure normalised to give the lattice covolume one, put $C=\operatorname{vol}(B_s(1)\times B_u(1))$ in these splitting coordinates. This includes the change-of-coordinates Jacobian. At every centre,

$$
m(B_n(x,r))=C r^d J^{-(n-1)}=:v_n(r).
$$

A largest $r$-separated set for $d_n$ (mutual distances at least $r$) covers $X$ by its open $r$-balls, while its open $r/2$-balls are disjoint. Its size therefore lies between $1/v_n(r)$ and $1/v_n(r/2)$. At every sufficiently small fixed $r$ its exponential growth rate is $\log J$, hence so is topological entropy. For metric entropy take a finite Borel partition of diameter less than $r$ (disjointify a finite cover by balls of radius less than $r/2$). Every nonempty $n$-name atom lies in the orbit ball about any of its points. Its Haar mass is at most $v_n(r)$, so the Shannon entropy of the joined partition is at least $-\log v_n(r)$. Divide by $n$ and pass to the limit. This gives $h_m(T)\ge\log J$ without requiring a generator; the ordinary inequality $h_m(T)\le h_{\rm top}(T)$ gives equality.

### Why the maximiser is unique

Use the Sinai–Bowen–Ruelle uniqueness theorem for a Hölder potential on a topologically transitive, locally maximal hyperbolic set of a $C^{1+\alpha}$ diffeomorphism (Climenhaga–Pesin–Zelerowicz, Theorem 3.6). Here $T$ is smooth, its derivative has the same hyperbolic splitting everywhere, and the invariant set is the whole manifold, hence locally maximal. The [character test](haar-correlations-and-inverse-fibres.md) gives mixing for Haar since no eigenvalue is a root of unity. Nonempty open sets have positive Haar mass, so for any two such sets $U,V$ we have $m(U\cap T^{-n}V)>0$ for all sufficiently large $n$. This gives the required topological transitivity. At the constant potential zero the theorem says that **among all invariant probabilities** exactly one maximises metric entropy. The volume calculation identifies it as Haar. No assumption on a competitor's mass on partition boundaries enters either step.

In Benoist–Paulin, Lemma 12.8's upper bound on the mass of a positive Haar atom of an $n$-letter Markov name should read $c_2J^{-n}$, not $c_2J^{-1}$: the endpoint calculation uses $n-1$ steps, with the extra fixed factor $J$ absorbed into the constant. Lemma 12.9 as stated does not imply Proposition 12.7. On the full bilateral two-shift, take the ergodic point mass at the all-zero word and the time-zero clopen partition. It generates under all integer shifts; the only positive atom at length $n$ has mass one. The bounds hold with both constants and the growth factor equal to one, yet there are $2^n$ words and the topological entropy is $\log 2$, not zero. The orbit-ball argument above estimates the size of the whole space, not just the names visible to one law.

## Sources

- Yves Benoist and Frédéric Paulin, [Systèmes dynamiques élémentaires, §12.5, Proposition 12.7 and Lemmas 12.8–9, pp. 140–141](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=140); §§10.4–10.5, Theorem 10.11, for the comparison of metric and topological entropy.
- Vaughn Climenhaga, Yakov Pesin and Agnieszka Zelerowicz, [Equilibrium states in dynamical systems via geometric measure theory](https://people.ucsc.edu/~rmont/classes/dynamical_systems/2019/EquilibriumMeasures_Oct19Bulletin.pdf), §3.4, especially Definition 3.5 and Theorem 3.6; §§3.5–3.6 explain the symbolic and specification proofs.
