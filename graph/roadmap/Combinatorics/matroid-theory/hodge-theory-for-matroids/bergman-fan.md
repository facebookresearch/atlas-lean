# Bergman fan of a matroid

Let $M$ be a loopless matroid of rank $r + 1$ on the ground set $E = \{0, 1, \dots, n\}$, with closure
operator $\mathrm{cl}_M$, and let $P(M)$ be the set of its [nonempty proper flats](proper-flat.md).
Put $N_E = \mathbb{Z}^E / \langle e_E \rangle$ and $N_{E,\mathbb{R}} = N_E \otimes_\mathbb{Z} \mathbb{R}$,
where $e_0, \dots, e_n$ is the standard basis of $\mathbb{Z}^E$ and $e_I = \sum_{i \in I} e_i$ for a
subset $I \subseteq E$; the images of $e_i$ and $e_I$ in $N_E$ and $N_{E,\mathbb{R}}$ are written the
same way.

A flag of nonempty proper flats is a chain $\mathcal{F} = \{F_1 \subsetneq F_2 \subsetneq \dots
\subsetneq F_l\} \subseteq P(M)$ (the empty flag included); write $\min \mathcal{F}$ for the
intersection of its members, that is $F_1$ if $\mathcal{F}$ is nonempty and $E$ if it is empty. A
subset $I \subseteq E$ is **compatible** with $\mathcal{F}$, written $I < \mathcal{F}$, if $I$ is a
proper subset of $\min \mathcal{F}$. For such a pair let $\sigma_{I < \mathcal{F}}$ be the cone in
$N_{E,\mathbb{R}}$ of nonnegative linear combinations of the vectors $e_i$ for $i \in I$ and $e_F$
for $F \in \mathcal{F}$.

The **Bergman fan** of $M$ is the collection of cones

$$\Sigma_M = \{\, \sigma_{I < \mathcal{F}} : I < \mathcal{F},\ \mathrm{cl}_M(I) \notin P(M) \cup \{E\},\ \mathcal{F} \subseteq P(M) \,\}.$$

It is a subfan of the normal fan of a polytope, and its cones are unimodular with respect to $N_E$.

## Depends on

- [Nonempty proper flats of a matroid](proper-flat.md), for the flags of flats

## Sources

- K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of Math. 188
  (2018), 381–452, read in arXiv:1511.02888v2, <https://arxiv.org/abs/1511.02888>: Section 2.1,
  p. 5 (the lattice $N_E$ and the vectors $e_I$), Section 2.2 and Definition 2.1, p. 6 (flags,
  $\min \mathcal{F}$ and compatible pairs), Definition 2.2, p. 7 (the cones, unimodular with respect
  to $N_E$), Section 3.2, p. 9 (flags of flats), Section 3.3 and Definition 3.2, p. 10 (the Bergman
  fan of an order filter $P$, with $P$ the set of all nonempty proper flats and $\widehat{P} =
  P \cup \{E\}$, written $\Sigma_M$), and Proposition 3.3, p. 10 (a subfan of the normal fan of a
  polytope). The arXiv version was read; it was not confirmed against the published text.
