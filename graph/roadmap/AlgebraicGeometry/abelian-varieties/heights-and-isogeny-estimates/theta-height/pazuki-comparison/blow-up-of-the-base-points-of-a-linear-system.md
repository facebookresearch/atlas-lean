# The blow-up of the base points of a hermitian linear system

Let $K$, $S = \operatorname{Spec} \mathcal{O}_K$, $\pi \colon \mathcal{X} \to S$,
$\overline{\mathcal{L}}$, $\overline{\mathcal{F}}$, the base-point subscheme $\mathcal{B}_{\mathcal{F}}$
with its ideal sheaf $\mathcal{I}_{\mathcal{B}_{\mathcal{F}}}$, and the morphism $i_K$ be as for the
[base-point multiplicities](base-point-multiplicities.md). Let $\nu \colon \widetilde{\mathcal{X}}
\to \mathcal{X}$ be the blowing up of $\mathcal{X}$ along $\mathcal{B}_{\mathcal{F}}$, the morphism

$$\nu \colon \widetilde{\mathcal{X}} = \underline{\operatorname{Proj}}_{\mathcal{X}} \Bigl(
\bigoplus_{n \ge 0} \mathcal{I}_{\mathcal{B}_{\mathcal{F}}}^n \Bigr) \longrightarrow \mathcal{X},$$

and let $E = \nu^*(\mathcal{B}_{\mathcal{F}})$ be the inverse image of $\mathcal{B}_{\mathcal{F}}$. Then:

- $E$ is an effective vertical Cartier divisor on the integral scheme $\widetilde{\mathcal{X}}$;
- $\nu$ restricts to an isomorphism $\nu^{-1}(\mathcal{X} \setminus \mathcal{B}_{\mathcal{F}}) \to
  \mathcal{X} \setminus \mathcal{B}_{\mathcal{F}}$;
- for every morphism of schemes $f \colon Y \to \mathcal{X}$ such that the inverse image of
  $\mathcal{B}_{\mathcal{F}}$ is an effective Cartier divisor on $Y$, there is a unique morphism $Y
  \to \widetilde{\mathcal{X}}$ over $\mathcal{X}$;
- $\nu$ is proper;
- the map $i_K \colon \widetilde{\mathcal{X}}_K \to \mathbb{P}(\mathcal{F}_K)$ extends uniquely to a
  morphism $i \colon \widetilde{\mathcal{X}} \to \mathbb{P}(\mathcal{F})$.

Pazuki obtains the extension $i$ by the very definition of a blowing up.

## Depends on

- [Base-point multiplicities of a hermitian linear system](base-point-multiplicities.md), for
  $\pi$, $\overline{\mathcal{L}}$, $\overline{\mathcal{F}}$, $\mathcal{B}_{\mathcal{F}}$,
  $\mathbb{P}(\mathcal{F})$ and $i_K$

## Proof depends on

This node has no prerequisites.

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: §4.1, the paragraph before Proposition 4.1 and the proof
  of Proposition 4.1, pp. 35–36; the numbering agrees with arXiv:0907.1458v2, §4.1, p. 14 there
  ("Let ν : X̃ → X be the blowing up of B_F, and let E := ν⋆(B_F). It is an effective vertical
  Cartier divisor on the integral scheme X̃. Let us consider the map i_K : X̃_K → P(F)_K."; "The map
  i_K : X̃_K → P(F)_K extends uniquely to a morphism i : X̃ → P(F), by the very definition of a
  blowing up."; "(it exists by the properness of the map ν : X̃ → X)"). (not read; unverified)
- The Stacks Project, commit `a04446e57ec1fbc252a871afcec7752fb2807b14`, Chapter Divisors,
  Section Blowing up,
  <https://github.com/stacks/stacks-project/blob/a04446e57ec1fbc252a871afcec7752fb2807b14/divisors.tex>,
  lines 8277–8467: Definition, Tag 01OG ("The blowing up of X along Z, or the blowing up of X in the ideal sheaf I
  is the morphism b : Proj_X(⊕_{n ≥ 0} I^n) → X"); Lemma, Tag 02OS, (1) and (2) ("b restricted to
  b^{-1}(X ∖ Z) → X ∖ Z is an isomorphism"; "the exceptional divisor E = b^{-1}(Z) is an effective
  Cartier divisor on X′"); Lemma, Tag 0806 ("Let C be the full subcategory of (Sch/X) consisting of
  Y → X such that the inverse image of Z is an effective Cartier divisor on Y. Then the blowing up
  b : X′ → X of Z in X is a final object of C").
