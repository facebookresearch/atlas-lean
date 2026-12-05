# The residue ring realization

For a discretely valued field $F$, uniformizer $\pi$ and residue field $\kappa$, the assignments $\eta\mapsto\eta$ and $[a]\mapsto[\bar u]+\langle\bar u\rangle m_\epsilon T$ for $a=\pi^m u$ extend to a graded ring map $\Theta_\pi\colon K_*^{MW}(F)\to A$.

## Proof sketch

For the twisted unit-product relation, the constant term is the usual unit product and the $T$ coefficient is the quadratic integer addition identity. The element $\eta$ commutes with $T$ because $\epsilon\eta=\eta$, and the defining relation $\eta h=0$ is inherited from $\kappa$. For the Steinberg relation, $v(a)>0$ makes $1-a$ reduce to $1$; $v(a)=0$ gives either the ordinary residue-field Steinberg relation or $[\bar a]=[1]=0$. For $v(a)<0$, $1-a$ has the same valuation and unit reduction $-\bar u$. The constant product vanishes; the $T$ coefficient simplifies to $(q_m-q_m^2)B$ using $\langle\bar u\rangle^2=1$ and the repeated-symbol identity. The quadratic integer law makes this coefficient zero. Thus the assignments respect all four defining relations.

## Depends on

- [The graded residue auxiliary ring](milnor-witt-residue-auxiliary-ring.md)
- [Quadratic integer coefficients](../symbol-identities/milnor-witt-quadratic-integer.md)

## Proof depends on

- [The quadratic integer addition law](../symbol-identities/milnor-witt-quadratic-integer-law.md)

## Sources

- Morel, *A¹-Algebraic Topology over a Field* — [author copy](https://www.math.lmu.de/~morel/Prepublications/A1TopologyLNM.pdf#page=69), Lemma 2.16, pp. 69–70: the Serre auxiliary ring and the checks of the defining relations, including negative valuations.
- Bachmann–Calmès–Déglise–Fasel–Østvær, Milnor–Witt Motives, Memoirs of the AMS (2025) — [source edition](https://doi.org/10.1090/memo/1572), Chapter 2, Theorem 1.1.1 and its references to Morel’s Theorem 3.15 and Lemma 3.16 in the published book for the Serre construction.
- Déglise, Notes on Milnor–Witt K-theory, arXiv:2305.18609v3 — [source edition](https://arxiv.org/abs/2305.18609v3), proof of Theorem 2.5.2.
