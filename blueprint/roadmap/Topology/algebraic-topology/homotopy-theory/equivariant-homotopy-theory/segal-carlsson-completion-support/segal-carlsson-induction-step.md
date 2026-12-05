# Carlsson’s representation-vanishing induction step

Let $G$ be a finite $p$-group and suppose that $\mathrm{SC}(L)$ holds for every $p$-group $L$ with $|L|<|G|$. If a nonzero representation $V$ with $V^G=0$ satisfies

$$
\lim_m\bigl(\tilde\pi_G^d(S^{mV})\bigr)^\wedge_p=0\qquad(d\in\mathbb Z),
$$

then $\mathrm{SC}(G)$ holds. Here the direct system defining $S^{\infty V}$ adds a zero vector and the inverse system applies cohomotopy; completion at $(p)$ is applied at each finite stage before taking the inverse limit.

## Proof sketch

Apply Proposition I.16 to the last two terms of the cofibration $\widetilde{E G}\to\widetilde{E G}\wedge S^{\infty V}\to\widetilde{E G}\wedge(S^{\infty V}/S^0)$. For the middle term use the hypothesis on $S^{\infty V}$ and its nonequivariant contractibility. For the last term use the smaller-group comparisons, via Lemma I.15, because $(S^{\infty V})^G=S^0$ and the quotient has only proper non-basepoint isotropy. Exactness gives the cohomotopy vanishing of $\widetilde{E G}$, which Lemma I.15 identifies with the $p$-completed comparison from Proposition I.14.

## Depends on

- [The graded Segal completion comparison](segal-burnside-completion-comparison.md)
- [The isotropy-separation cofiber](../fixed-points-and-burnside-rings/geometric-and-categorical-fixed-points/isotropy-separation-cofiber.md)
- [Representation spheres](../finite-group-foundations/group-spaces-and-cells/representation-sphere.md)

## Proof depends on

- [Reduction of Segal completion to p-groups](segal-carlsson-p-group-reduction.md)

## Sources

- Gunnar Carlsson, Equivariant stable homotopy and Segal’s Burnside ring conjecture, Annals of Mathematics 120 (1984), 189–224 — [published edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/carlsson-ocr.pdf), §I, Proposition I.14, Lemma I.15, Proposition I.16, and Theorem A(b), pp. 197–198; proof of Theorem A(b) in §II, pp. 199–200.
