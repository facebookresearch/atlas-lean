# Bergman fan of a matroid

Let $M$ be a loopless matroid of rank $r + 1$ on the ground set $E = \{0, 1, \dots, n\}$, with closure
operator $\mathrm{cl}_M$, and let $P(M)$ be the set of its [nonempty proper flats](proper-flat.md).
Put $N_E = \mathbb{Z}^E / \langle e_E \rangle$ and $N_{E,\mathbb{R}} = N_E \otimes_\mathbb{Z} \mathbb{R}$,
where $e_0, \dots, e_n$ is the standard basis of $\mathbb{Z}^E$ and $e_I = \sum_{i \in I} e_i$ for a
subset $I \subseteq E$; the images of $e_i$ and $e_I$ in $N_E$ and $N_{E,\mathbb{R}}$ are written the
same way.

A flag of nonempty proper flats is a chain $\mathcal{F} = \{F_1 \subsetneq F_2 \subsetneq \dots
\subsetneq F_l\} \subseteq P(M)$ (the empty flag included); write $\min \mathcal{F}$ for $F_1$ if
$\mathcal{F}$ is nonempty and for $E$ otherwise. A subset $I$ of $\min \mathcal{F}$ of cardinality
less than $\mathrm{rk}_M(\min \mathcal{F})$ is **compatible** with $\mathcal{F}$ in $M$, written
$I <_M \mathcal{F}$. For such a pair let $\sigma_{I <_M \mathcal{F}}$ be the cone in
$N_{E,\mathbb{R}}$ of nonnegative linear combinations of the vectors $e_i$ for $i \in I$ and $e_F$
for $F \in \mathcal{F}$.

The **Bergman fan** of $M$ is the collection of cones

$$\Sigma_M = \{\, \sigma_{I <_M \mathcal{F}} : I <_M \mathcal{F},\ \mathrm{cl}_M(I) \notin P(M) \cup \{E\},\ \mathcal{F} \subseteq P(M) \,\}.$$

It is a subfan of the normal fan of a polytope, its cones are unimodular with respect to $N_E$, and
its primitive ray generators are the vectors $e_i$ for the elements $i$ whose closure is not in
$P(M)$ together with the vectors $e_F$ for the flats $F \in P(M)$.

## Remarks

The source's claims beyond the statement above. Adiprasito, Huh and Katz define more generally the
Bergman fan $\Sigma_{M,P}$ of any order filter $P \subseteq P(M)$, by the same formula with $P$ in
place of $P(M)$, write $\Sigma_M$ for the case $P = P(M)$, and identify $\Sigma_M$ with the fine
subdivision of the tropical linear space of $M$ (Section 3.3, Definition 3.2).

## Depends on

- [Nonempty proper flats of a matroid](proper-flat.md), for the flags of flats

## Sources

- K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of Math. 188
  (2018), 381–452, read in arXiv:1511.02888v2, <https://arxiv.org/abs/1511.02888>: Section 2.1,
  p. 5 (the lattice $N_E$ and the vectors $e_I$), Definition 2.2, p. 7 (the cones, unimodular with
  respect to $N_E$), Definition 3.1, p. 9 (compatible pairs in $M$), Section 3.3 and Definition 3.2,
  p. 10 (the Bergman fan $\Sigma_{M,P}$, and $\Sigma_M$ for $P = P(M)$), Proposition 3.3, p. 10 (a
  subfan of the normal fan of a polytope), and Section 4.3, p. 16 (its primitive ray generators).
  The arXiv version was read; it was not confirmed against the published text.
