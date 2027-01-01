# Monads, lax monad maps and represented modules

For an adjunction l ⊣ r in a bicategory B, construct the monad on its source with underlying endomorphism l ≫ r (written rl in functional order), its given unit, and multiplication obtained by whiskering the counit r ≫ l → 1 with l and r and inserting the associators. Construct monads and lax maps of monads: a map from (C₀,t₀) to (C₁,t₁) consists of m:C₀ → C₁ and φ:t₁m → mt₀ in functional composition order, with the unit and multiplication compatibility diagrams. Two-cells between such maps satisfy the corresponding compatibility square. Include represented module actions tf → f in B(W,C), their induced functors under lax monad maps, and the induced natural transformations under two-cells of monad maps.

## Depends on

- [Bicategory](bicategories-and-two-cells.md)
- [Pseudofunctor](pseudofunctors-transformations.md)
- [Adjunction in a bicategory](bicategorical-prerequisites/adjunctions.md)
- [Mate equivalence in a bicategory](bicategorical-prerequisites/mates.md)
- [Mates preserve vertical pasting](bicategorical-prerequisites/mates-vertical-pasting.md)
- [Mates preserve horizontal pasting](bicategorical-prerequisites/mates-horizontal-pasting.md)
- [Mates preserve a square of squares](bicategorical-prerequisites/mates-square-pasting.md)
- [Precomposition between hom-categories](bicategorical-prerequisites/precomposing.md)
- [Postcomposition between hom-categories](bicategorical-prerequisites/postcomposing.md)
- [Lax functor between bicategories](bicategorical-prerequisites/lax-functors.md)
- [Lax transformation between lax functors](bicategorical-prerequisites/transformations/lax-between-lax.md)
- [Strong transformation between lax functors](bicategorical-prerequisites/transformations/strong-between-lax.md)
- [Modifications of lax transformations between lax functors](bicategorical-prerequisites/transformations/modifications-lax-lax.md)
- [Bicategory of lax functors and lax transformations](bicategorical-prerequisites/transformations/lax-lax-bicategory.md)

## Proof depends on

- [Naturality of the left unitor in a bicategory](../naturality-of-the-left-unitor-in-a-bicategory.md)
- [Exchange of left and right whiskering in a bicategory](../exchange-of-left-and-right-whiskering-in-a-bicategory.md)

## Expansion

1. The monad induced by an adjunction, retaining its unit, counit and the associators in the multiplication.
2. Monads and lax maps of monads with every unit and multiplication compatibility equation.
3. Two-cells between lax monad maps and their compatibility squares.
4. Represented module actions, their induced functors and the induced natural transformations.

## Monad maps as lax transformations

Let 1 denote the terminal bicategory, and define Mnd(B) as the bicategory of lax functors 1 → B, lax transformations and modifications. A lax functor T is a monad: its sole object is C, its sole one-cell image is t:C → C, and its identity and composition constraints are the unit η:1_C → t and multiplication μ:t ≫ t → t.

In the displayed formulas, f ≫ g means first f, then g.

A lax transformation T₀ → T₁ is a monad map with carrier m:C₀ → C₁ and comparison φ:m ≫ t₁ → t₀ ≫ m. Its identity and composition equations are exactly the unit and multiplication compatibility laws. A modification τ:m → n satisfies

\[
(\tau\triangleright t_1)\;\phi_n
=\phi_m\;(t_0\triangleleft\tau).
\]

These maps and modifications are arbitrary; their comparison two-cells need not be invertible. This is the direction written t₁m → mt₀ in functional composition order.

## Fieldwise represented-algebra equivalence

For W in B, let J_W be the trivial monad with underlying 1_W, unit the identity, and multiplication (λ_{1_W}).hom; the right unitor gives the same multiplication. The represented monad t_* on B(W,C) sends f to f ≫ t and γ to γ ▷ t. Its unit at f is (ρ_f).inv followed by f ◁ η, and its multiplication is (α_{f,t,t}).hom followed by f ◁ μ.

Construct mutually inverse functors between the Eilenberg–Moore algebras of t_* and Mnd(B)(J_W,T). On objects, the correspondence is

\[
\delta:f\mathbin{\gg}t\longrightarrow 1_W\mathbin{\gg}f
\quad\longleftrightarrow\quad
a=\delta\;(\lambda_f).\mathrm{hom}:f\mathbin{\gg}t\longrightarrow f,
\qquad
\delta=a\;(\lambda_f).\mathrm{inv}.
\]

The identity and composition laws of the lax transformation become the algebra laws

\[
(f\triangleleft\eta)\;a=(\rho_f).\mathrm{hom},\qquad
(\alpha_{f,t,t}).\mathrm{hom}\;(f\triangleleft\mu)\;a
=(a\triangleright t)\;a.
\]

Both functors retain the carrier f and a morphism γ:f → g. The modification equation

\[
(\gamma\triangleright t)\;\delta_g
=\delta_f\;(1_W\triangleleft\gamma)
\]

is equivalent, by left-unitor naturality, to the algebra-homomorphism equation

\[
(\gamma\triangleright t)\;a_g=a_f\;\gamma.
\]

The two object maps are inverse by the inverse laws of λ_f; the hom maps are the identity. Thus the correspondence constructs the category equivalence, including its identity and composition laws.

## Induced functors and natural transformations

Apply postcomposition in the actual bicategory Mnd(B) to a lax monad map (m,φ):T₀ → T₁. Through the fieldwise equivalence, its induced algebra functor sends (f,a) to the carrier f ≫ m with action

\[
(\alpha_{f,m,t_1}).\mathrm{hom}\;(f\triangleleft\phi)\;
(\alpha_{f,t_0,m}).\mathrm{inv}\;(a\triangleright m).
\]

It sends an algebra morphism γ to γ ▷ m. A compatible modification τ:m → n gives the natural transformation with component f ◁ τ. Its compatibility equation above makes every component an algebra morphism; whiskering exchange gives naturality in γ. The identity-map comparison φ=(λ_t).hom followed by (ρ_t).inv induces the identity-functor comparison with component (ρ_f).hom. For composable monad maps m,n, the composition comparison from successive transport to transport by m ≫ n has component (α_{f,m,n}).hom. These comparisons satisfy the triangle and pentagon laws.

The dependence on W is also retained. A one-cell h:W′ → W gives the trivial-monad map J_h:J_{W′} → J_W with invertible comparison (ρ_h).hom followed by (λ_h).inv. It is a strong transformation between the terminal-source lax functors; h itself need not be invertible. Precomposition with J_h gives the corresponding functor of represented algebra categories, and its action on two-cells and its composition comparisons are those of precomposition in Mnd(B).

## Moving-base ordinary algebras

For ordinary monads T₀ on C₀ and T₁ on C₁, a functor F:C₀ → C₁ and a natural transformation φ:T₁F → FT₀ satisfying the unit and multiplication squares define an algebra functor by

\[
(A,a)\longmapsto (FA,\phi_A\;F(a)),\qquad h\longmapsto F(h).
\]

A natural transformation τ:F → G with T₁τ followed by ψ equal to φ followed by τT₀ induces the algebra natural transformation with component τ_A. The ordinary Eilenberg–Moore algebra 2-functor supplies these constructions and their identity and composition laws. To obtain represented algebras in an arbitrary B, apply the represented Hom pseudofunctor and its action on monads and monad maps, then this ordinary algebra 2-functor. Eilenberg–Moore objects in B, an adjoint for F, and invertibility of φ are not hypotheses of this construction.

## References

- Niles Johnson and Donald Yau, [*2-Dimensional Categories*](https://doi.org/10.1093/oso/9780198871378.001.0001), Oxford University Press, 2021: Definition 6.4.2 and Explanation 6.4.3 define monads, lax monad maps, their two-cells and represented monads via terminal-source lax functors (pp. 188–189). [Readable author version](https://arxiv.org/abs/2002.06055v3).
- Stephen Lack and Adrian Miranda, [*What is the universal property of the 2-category of monads?*](https://tac.mta.ca/tac/volumes/42/1/42-01.pdf), *Theory and Applications of Categories* 42 (1) (2024), 2–18: Theorem 4.18 and the concluding argument on p. 17 recover the right Cat-enriched adjoint to K → Mnd(K) when K has Eilenberg–Moore objects. At K=Cat this is the ordinary Eilenberg–Moore algebra 2-functor, on arbitrary lax monad maps and compatible two-cells.
- Stephen Lack, *A 2-categories companion*, in *Towards Higher Categories*, IMA Volumes in Mathematics and its Applications 152, Springer, 2010, 105–191, §§8.1–8.2. The [author manuscript, arXiv:math/0702535v1](https://arxiv.org/pdf/math/0702535v1), pp. 56–59, gives the algebra universal property on functors and natural transformations, the cell φ:sF → Ft and its compatible two-cell lifting.
- Niels van der Weide, [*The Formal Theory of Monads, Univalently*](https://doi.org/10.46298/LMCS-21(1:16)2025), *Logical Methods in Computer Science* 21 (1) (2025), 16:1–16:30; [published PDF](https://arxiv.org/pdf/2212.08515v7). Definitions 3.1–3.4 (pp. 16:10–16:12) give monads, lax maps and compatible two-cells in an arbitrary bicategory. Construction 4.9 (pp. 16:14–16:15) gives the trivial-monad pseudofunctor; Construction 4.11 (p. 16:15) gives the represented monad; Construction 4.15 (pp. 16:15–16:16) carries monad maps and two-cells through any pseudofunctor with its identitor and compositor. Construction 7.8 (pp. 16:23–16:24) supplies the monad induced by an adjunction.
- Mathlib v4.36.0: [the bicategory of lax functors and lax transformations](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/FunctorBicategory/Lax.lean#L101 "CategoryTheory.Lax.LaxTrans.LaxFunctor.bicategory"), [precomposition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Basic.lean#L472 "CategoryTheory.Bicategory.precomposing") and [postcomposition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Basic.lean#L486 "CategoryTheory.Bicategory.postcomposing") construct the induced functors and their natural transformations on the hom-categories of Mnd(B). Their associator and unitor comparisons retain the specified bicategory data.
