# Gamma, McDuff and super McDuff properties

Let $(N,\tau)$ be a II$_1$ factor. Use the finite-set formulation of property Gamma: for every finite subset $F\subset N$ and $\varepsilon>0$ there is a unitary $u\in N$ with $\tau(u)=0$ and $\|ux-xu\|_2<\varepsilon$ for every $x\in F$, where $\|x\|_2=\tau(x^*x)^{1/2}$. A non-Gamma factor does not have this property. See Farah, Hart and Sherman, Section 3.2.2.

For an arbitrary II$_1$ factor $N$, use the McDuff condition of Farah, Hart and Sherman III, Proposition 3.9(1): for every finite subset $F\subset N$, the relative commutant $W^*(F)'\cap N^{\mathcal U}$ contains a copy of $M_2(\mathbb C)$. Here $N$ is embedded diagonally in $N^{\mathcal U}$ and $\mathcal U$ is a fixed nonprincipal ultrafilter on $\mathbb N$. Conditions (1)–(3) of that proposition define the same class for arbitrary II$_1$ factors. For separable factors they are also equivalent to $N\overline\otimes R\cong N$, where $R$ is the hyperfinite II$_1$ factor; tensor absorption is not substituted for the finite-set condition in the nonseparable case.

The survey calls $N$ super McDuff when the relative commutant $N'\cap N^{\mathcal U}$ is a II$_1$ factor, with $N$ embedded diagonally. Goldbring, Jekel, Kunnawalkam Elayavalli and Pi, Remark 3.2, extend the separable super McDuff notion using a finitary criterion and the McDuff condition above. Their Definition 3.3 gives uniform super McDuffness in that setting (arXiv:2303.02809v1). The survey's ultrapower wording and the finitary extension are not identified for arbitrary factors.

The survey calls a non-Gamma factor pseudocompact when it is elementarily equivalent to a tracial matrix ultraproduct $\mathbb M^{\mathcal U}$. This is the survey's convention, not topological compactness or an identification with other uses of pseudofiniteness.

Uniform super McDuffness is the property of Definition 3.3 in the cited author manuscript of Goldbring, Jekel, Kunnawalkam Elayavalli and Pi, whose paper is published in Mathematische Annalen. In nonseparable settings, the ultrapower and finitary formulations must not be exchanged without a theorem that applies in that setting.

## Depends on

- [Tracial-ultraproduct conventions](tracial-ultraproduct-conventions.md)
- [Finite-set property Gamma](property-gamma.md)
- [Finite-set McDuffness](finite-set-mcduffness.md)
- [Central-sequence algebra](central-sequence-algebra.md)

## Proof depends on

No solution to a question is assumed by these definitions.

## Expansion

Separate the finite-set Gamma and McDuff conditions, the central-sequence algebra and the uniform super McDuff definition. State each equivalence with its exact separability and ultrafilter hypotheses; retain the finite-set McDuff condition when separability is unstated.
- Obtain settled sources for the survey's super McDuff and pseudocompact conventions before promoting them to ready definition pages.
- State the finitary factoriality criterion of Goldbring–Jekel–Kunnawalkam Elayavalli–Pi, Proposition 3.1, the arbitrary-factor finitary super McDuff definition indicated by their Remark 3.2, and their uniform super McDuff definition, Definition 3.3, each on its own page. Source the meaning of $\mathcal P_2(M)$ in Goldbring–Jekel–Kunnawalkam Elayavalli–Pi, Proposition 3.1 and Definition 3.3, where $M$ denotes their II$_1$ factor, and resolve the empty-set maxima in Definition 3.3.
- Represent the unstated proof steps used in Proposition 3.1: saturation, projection-pair and unitary representatives in the ultrapower, unitary conjugacy in a factorial relative commutant, and the strong-operator-topology dense sets used in its proof.
- Complete the proof dependencies of the two McDuff equivalence pages: [Sdiv, Remark 2.12], the arguments analogous to Farah–Hart–Sherman, Propositions 3.6 and 3.7(3), used in the proof of their Proposition 3.9, and McDuff's work cited as [M].
- If a Gamma axiomatizability result is added, represent the trace-zero-unitary perturbation cited in Farah–Hart–Sherman, Section 3.2.2, as [SS, Corollary 13.4.3]. No such result is asserted by the Gamma definition page.
- Keep finite-set McDuffness when separability is unstated. Do not identify the arbitrary-factor finitary super McDuff extension with the survey's ultrapower formulation without a theorem applying in that setting.

## Sources

- [Elayavalli, survey v3, Problems 3 and 15–22 and surrounding definitions](https://arxiv.org/abs/2511.20377v3).
- [Farah, Hart and Sherman, Model theory of operator algebras III: elementary equivalence and II_1 factors, Bulletin of the London Mathematical Society 46 (2014), 609–628](https://doi.org/10.1112/blms/bdu012).
- [Version read: arXiv:1111.0998v1, Section 3.2.2 and Proposition 3.9 (Section 3.2.3) with its nonseparable caveat](https://arxiv.org/abs/1111.0998v1).
- [Goldbring, Jekel, Kunnawalkam Elayavalli and Pi, Uniformly super McDuff II_1 factors, Mathematische Annalen 391 (2025), 2757–2781](https://doi.org/10.1007/s00208-024-02959-w).
- [Version read: arXiv:2303.02809v1, introduction and Definition 3.3; numbering refers to this manuscript](https://arxiv.org/abs/2303.02809v1).
