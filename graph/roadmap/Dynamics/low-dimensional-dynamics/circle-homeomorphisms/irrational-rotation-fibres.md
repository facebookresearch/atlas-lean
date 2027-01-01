# Fibres of the irrational rotation coordinate

Let $f$ be an orientation-preserving homeomorphism of the unit circle $\mathbb T$ with irrational rotation number $a$. A rotation coordinate $h$ sends an orbit of $f$ to an orbit of $R_a:z\mapsto z+a$ with its time labels intact. It need not distinguish points: inserting an interval over a point and carrying that interval along the orbit is invisible in the rotation coordinate.

## Expansion

- Construct a continuous surjection $h:\mathbb T\to\mathbb T$ with $hf=R_a h$ and a nondecreasing degree-one lift. For a lift $F$ of drift $t$ and a fixed real $x$, the points $F^n(x)+j$ have the order of $nt+j$ for $n,j\in\mathbb Z$. Sending the former to the latter extends by ordered cuts: a jump would skip part of the dense target, and a gap in the source is filled by a constant. Degree one does not make this extension strictly increasing.
- Every fibre is a singleton or a proper closed arc. The nondegenerate fibres are at most countable (their interiors are disjoint), and $f$ takes each fibre onto the fibre over its rotated value. All integer iterates of any one such interior are pairwise disjoint.
- Remove the open interiors of all nondegenerate fibres. The remainder $K$ is the common forward $\omega$-limit set of every point and the unique nonempty minimal closed invariant set. If there is a nondegenerate fibre, $K$ is a Cantor set and meets each such fibre in both endpoints. Indeed any neighbourhood of a point of $K$ contains the full inverse image of a nonempty open arc of rotation values; every rotation orbit visits that arc at arbitrarily large positive times. A point inside a fibre interior has a wandering neighbourhood instead.
- The following are equivalent: $f$ has a dense orbit; no nonempty open arc has pairwise disjoint integer iterates; $h$ is injective; $f$ is positively conjugate to $R_a$. In that case every orbit is dense. Two conjugacies to this same rotation differ only by a rotation of the target, since a map commuting with $R_a$ is determined by its value on one dense orbit.
- For every $N\ge1$ there is an orientation-preserving homeomorphism $u_N$ taking $f^j(0)$ to $ja$ for $-N\le j\le N$. The finite labelled sets have the same cyclic order, so one can interpolate on their consecutive gaps even if the full orbit upstairs is not dense.
- For each $\varepsilon>0$ a positive change of coordinates $u$ satisfies $\sup_z d(ufu^{-1}(z),R_a(z))<\varepsilon$, with $d$ the unit-circle distance. Choose a rotation sample of mesh less than $\varepsilon$ and match one more iterate at each end. The two maps then send each sample gap into the same rotated gap. This puts the rotation in the uniform closure of the conjugates, not necessarily among the conjugates themselves.

## Depends on

- [Periodic orbits in circle order](periodic-orbits-in-circle-order.md)

## Proof depends on

- [Weyl's criterion](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/weyl-criterion.md): for an irrational representative $t$ of $a$ and nonzero integer $m$, the character averages of $nt$ tend to zero by the geometric sum formula. Thus every open rotation arc is hit at arbitrarily large times.
- [Hitting arcs between two points of one orbit](hitting-arcs-between-orbit-points.md)

## Sources

- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), Orsay M2, 2026–27, remark (2) after Theorem 9.4, Theorem 9.5 and Lemma 9.6, pp. 211–215; E.106, p. 377 and pp. 399–400.
- Yves Benoist and Frédéric Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §5.2, Proposition 5.2, pp. 39–40 (density for the irrational translation).
