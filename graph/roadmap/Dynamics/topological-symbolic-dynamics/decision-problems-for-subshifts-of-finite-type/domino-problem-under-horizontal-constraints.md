# The domino problem under horizontal constraints is undecidable exactly when the constraints allow a non-periodic row

For a fixed one-dimensional subshift of finite type $H$, deciding whether a two-dimensional subshift of finite type whose rows all lie in $H$ is empty is possible exactly when every point of $H$ is periodic; otherwise the problem is undecidable.

Let $\mathcal{A}$ be a finite alphabet and $H \subseteq \mathcal{A}^{\mathbb{Z}}$ a one-dimensional SFT, fixed beforehand. For a finite set $\mathcal{F}$ of forbidden finite patterns over $\mathcal{A}$ in $\mathbb{Z}^2$, the subshift $X_{\mathcal{F}}$ *with added horizontal constraints from $H$* is

$$
X_{H,\mathcal{F}} = \{ x \in X_{\mathcal{F}} : (x_{k,j})_{k \in \mathbb{Z}} \in H \text{ for every } j \in \mathbb{Z} \},
$$

the two-dimensional SFT defined by $\mathcal{F}$ in which every row is a point of $H$. The *domino problem under horizontal constraints* $H$ is the set

$$
\mathrm{DP}_h(H) = \{ \langle \mathcal{F} \rangle : X_{H,\mathcal{F}} \ne \emptyset \},
$$

where $\langle \mathcal{F} \rangle$ is an encoding of the finite set $\mathcal{F}$; the input is $\mathcal{F}$ alone, and $H$ is a parameter.

**Theorem.** $\mathrm{DP}_h(H)$ is decidable if and only if every point of $H$ is periodic (Proposition 2.2 of the source). Thus, if $H$ contains a point that is not periodic, $\mathrm{DP}_h(H)$ is undecidable.

## Depends on

- [Subshifts with added horizontal constraints](subshifts-with-added-horizontal-constraints.md)
- [Subshifts of finite type on a finitely generated group](subshifts-of-finite-type-on-groups.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Simulation by added horizontal constraints](simulation-by-added-horizontal-constraints.md)
- [Roots of two-dimensional subshifts](roots-of-two-dimensional-subshifts.md)

## Expansion

- Prove that if every point of a one-dimensional SFT $H$ is periodic, there is an integer $p>0$ such that $h_{k+p}=h_k$ for every $h\in H$ and $k\in\mathbb{Z}$, including when $H=\emptyset$ (stated without proof in Esnay and Sablik, 2023, Section 2.2, proof of Proposition 2.2)
- Define condition D on the [Rauzy graph](rauzy-graphs-of-one-dimensional-sfts.md) in the characterization of nearest-neighbor one-dimensional SFTs $H$ for which non-emptiness with fixed horizontal constraints $H$ and input vertical constraints from a one-dimensional SFT $V$ is decidable (Esnay and Sablik, 2023, Section 5, Theorem 5.2)

## Sources

- S. J. Esnay and M. Sablik, "Parametrization by horizontal constraints in the study of algorithmic properties of $\mathbb{Z}^2$-subshifts of finite type", Discrete and Continuous Dynamical Systems 43 (2023), no. 5, 2002–2046, https://doi.org/10.3934/dcds.2023001; read in arXiv:2203.00434v2 (the definition of $X_{H,\mathcal{F}}$ in Section 1, the definition of $\mathrm{DP}_h(H)$, Propositions 2.1 and 2.2 in Section 2, and Theorem 5.2 of arXiv:2203.00434v2).
