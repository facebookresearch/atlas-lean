# The residue ring realization

For a discretely valued field F, uniformizer pi and residue field kappa, the assignments eta↦eta and[a]↦[ubar]+⟨ubar⟩m_epsilon T for a=pi^m u extend to a graded ring map Theta_pi:K_*^MW(F)→A.

## Proof sketch

MW2 has the usual unit-product constant term; its T coefficient is the quadratic integer addition identity, so it is preserved. Eta commutes with T because epsilon eta=eta, and MW4 is inherited from kappa. For Steinberg, v(a)>0 makes1−a reduce to1; v(a)=0 gives either the ordinary residue-field Steinberg relation or[abar]=[1]=0. For v(a)<0,1−a has the same valuation and unit reduction−ubar. The constant product vanishes; the T coefficient simplifies to(q_m−q_m²)B using ⟨ubar⟩²=1 and the repeated-symbol identity. The quadratic integer law kills it. Thus all four defining relations are checked.

## Depends on

- [The graded residue auxiliary ring](milnor-witt-residue-auxiliary-ring.md)
- [Quadratic integer coefficients](../symbol-identities/milnor-witt-quadratic-integer.md)

## Proof depends on

- [The quadratic integer addition law](../symbol-identities/milnor-witt-quadratic-integer-law.md)

## Sources

- Morel, *A¹-Algebraic Topology over a Field* — [author edition](https://www.math.lmu.de/~morel/Prepublications/A1TopologyLNM.pdf#page=69), Lemma 2.16, pp. 69–70: the Serre auxiliary ring and the checks of the defining relations, including negative valuations.
- Bachmann–Calmès–Déglise–Fasel–Østvær, Milnor–Witt Motives, Memoirs of the AMS (2025) — [source edition](https://doi.org/10.1090/memo/1572), Chapter 2 Theorem 1.1.1 and the cited original Morel3.15/3.16 Serre construction.
- Déglise, Notes on Milnor–Witt K-theory, arXiv:2305.18609v3 — [source edition](https://arxiv.org/abs/2305.18609v3), Theorem 2.5.2 proof route; all four relations and the negative-valuation case verified explicitly here.
