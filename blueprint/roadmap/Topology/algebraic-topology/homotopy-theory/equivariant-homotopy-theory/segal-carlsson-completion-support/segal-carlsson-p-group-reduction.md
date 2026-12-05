# Reduction of Segal completion to p-groups

The assertion $\mathrm{SC}(G)$ holds for every finite group if and only if it holds for every finite $p$-group, with $p$ ranging over all primes. For a fixed finite $p$-group $G$, $\mathrm{SC}(G)$ is equivalent to the assertion that for every $d\in\mathbb Z$ the skeletal collapses induce an isomorphism

$$
\bigl(\tilde\pi_G^d(S^0)\bigr)^\wedge_p\longrightarrow
\lim_k\bigl(\tilde\pi_G^d(EG^{(k)}_+)\bigr)^\wedge_p.
$$

Here $(-)^\wedge_p$ is ordinary $(p)$-adic completion of an abelian group, applied to both the source and each target stage.

## Proof sketch

The completed Burnside Green functor satisfies induction from subgroups of prime-power order. For a $p$-group, the restriction-to-the-trivial-subgroup kernels have the same $(p)$-adic and $I(G)$-adic topologies; the common canonical split summand is also $p$-completed in the displayed comparison. This is an equivalence of isomorphism assertions, not an identification of the two completions on the entire source.

## Depends on

- [The graded Segal completion comparison](segal-burnside-completion-comparison.md)
- [The Burnside ring of a finite group](../fixed-points-and-burnside-rings/burnside-and-splittings/finite-group-burnside-ring.md)
- [Borel homotopy fixed points of the underlying naive action](../fixed-points-and-burnside-rings/geometric-and-categorical-fixed-points/borel-homotopy-fixed-points.md)

## Proof depends on

- [The stable Mackey double-coset formula](../change-of-groups-and-mackey-functors/stable-mackey-double-coset-formula.md)

## Sources

- Gunnar Carlsson, Equivariant stable homotopy and Segal’s Burnside ring conjecture, Annals of Mathematics 120 (1984), 189–224 — [published edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/carlsson-ocr.pdf), Propositions I.13–I.14, pp. 196–197.
- L. G. Lewis Jr., J. P. May, and J. E. McClure, Classifying G-spaces and the Segal conjecture, Canadian Mathematical Society Conference Proceedings 2, Part 2 (1982), 165–179 — [published edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/LMM-Segal-ocr.pdf), §1, Theorem 8 and its consequence using the reduction theorem, pp. 171–174 (the work cited for I.13).
- J. P. May and J. E. McClure, A reduction of the Segal conjecture, Canadian Mathematical Society Conference Proceedings 2, Part 2 (1982), 209–222 — [published edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/May-McClure-ocr.pdf), Theorem A and Proposition B, p. 209; Lemma 5 and Theorem 13/Proposition 14 in §§1–2, pp. 214–218 (the reduction and the two completions).
