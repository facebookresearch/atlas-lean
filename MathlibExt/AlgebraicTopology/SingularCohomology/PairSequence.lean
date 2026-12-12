/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomCochainComplexShortExact
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeHomology
public import MathlibExt.AlgebraicTopology.SingularHomology.Integral
public import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# The cohomology long exact sequence of a pair

The inclusion of the subspace chains splits in each degree by a projection on singular
simplices. This is not a chain retraction. Applying the contravariant Hom complex to the
integral chain sequence nevertheless gives a short exact sequence of cochain complexes,
with its natural connecting morphism and a lift-and-coboundary description.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.1,
  pp. 199–200 (relative groups and the exact sequence), p. 201 (naturality for maps of pairs);
  §2.1, Theorem 2.16 and its proof, pp. 116–118 (the connecting construction).
  Page numbers here are those of that edition.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex

universe u

namespace AlgebraicTopology

private def summandRetraction {I J : Type u} (R : AddCommGrpCat.{u}) (i : I → J)
    (hi : Function.Injective i) : SplitMono ((sigmaConst.obj R).map (↾i)) := by
  classical
  let r (j : J) : R ⟶ ∐ fun _ : I => R :=
    if h : ∃ k, i k = j then Sigma.ι (fun _ : I => R) h.choose else 0
  refine ⟨Sigma.desc r, ?_⟩
  apply Sigma.hom_ext
  intro k
  change Sigma.ι _ k ≫ Sigma.map' (f := fun _ : J => R) (g := fun _ : I => R) i (fun _ => 𝟙 R) ≫
    Sigma.desc r = _
  erw [Sigma.ι_comp_map'_assoc, Category.id_comp, Sigma.ι_comp_desc, Category.comp_id]
  have hk : ∃ a, i a = i k := ⟨k, rfl⟩
  simp only [r, dite_eq_left hk, hi hk.choose_spec]

/-- **The relative-to-absolute cochain sequence of a pair.** For a topological pair $(X,A)$
and an abelian group $G$, the sequence $C^*(X,A;G)\to C^*(X;G)\to C^*(A;G)$ is
contravariant in maps of pairs. The arrows precompose with the integral chain quotient and
the inclusion of subspace chains, respectively.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 199–200 and p. 201. -/
def singularCochainPairSequence (G : AddCommGrpCat.{u}) :
    TopPair.{u}ᵒᵖ ⥤ ShortComplex (CochainComplex AddCommGrpCat.{u} ℕ) :=
  (singularPairShortComplexFunctor.{u} AddCommGrpCat.{u} singularIntegralCoefficients).op ⋙
    ShortComplex.opFunctor _ ⋙ (homCochainComplexFunctor AddCommGrpCat G).mapShortComplex

@[simp]
lemma singularCochainPairSequence_inclusion_apply (G : AddCommGrpCat.{u}) (P : TopPair.{u}) (n : ℕ)
    (φ : ((singularCochainPairSequence G).obj (op P)).X₁.X n) :
    (((singularCochainPairSequence G).obj (op P)).f.f n) φ =
      (relativeSingularChainQuotient _ singularIntegralCoefficients P).f n ≫ φ := rfl

@[simp]
lemma singularCochainPairSequence_restriction_apply (G : AddCommGrpCat.{u}) (P : TopPair.{u})
    (n : ℕ) (φ : ((singularCochainPairSequence G).obj (op P)).X₂.X n) :
    (((singularCochainPairSequence G).obj (op P)).g.f n) φ =
      (singularIntegralChainFunctor.map P.map).f n ≫ φ := rfl

/-- **Short exactness of singular cochains of a pair.** For a topological pair $(X,A)$ and
any abelian group $G$, the sequence from the relative cochains to the cochains of $X$ and
then to those of $A$ is short exact as a sequence of cochain complexes.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 199–200. -/
theorem singularCochainPairSequence_shortExact (G : AddCommGrpCat.{u}) (P : TopPair.{u}ᵒᵖ) :
    ((singularCochainPairSequence G).obj P).ShortExact := by
  apply homCochainShortComplex_shortExact_of_degreewise_splitMono _
    (singularPairShortComplex_shortExact _ singularIntegralCoefficients P.unop)
  intro n
  let i := (TopCat.toSSet.map P.unop.map).app (op (SimplexCategory.mk n))
  exact summandRetraction singularIntegralCoefficients i (injective_of_mono i)

/-- **Natural long exact sequence of a pair in singular cohomology.** For any abelian group
$G$ and $n\ge 0$, the successive terms $H^n(X,A;G)$, $H^n(X;G)$, $H^n(A;G)$,
$H^{n+1}(X,A;G)$, $H^{n+1}(X;G)$, and $H^{n+1}(A;G)$ form an exact sequence, contravariant
in maps of pairs. The first two arrows in each degree are induced by inclusion of relative
cochains and restriction to $A$; the arrow raising degree is the connecting homomorphism.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, p. 200 (exact sequence) and p. 201 (naturality). -/
def singularCohomologyPairExactSequence (G : AddCommGrpCat.{u}) (n : ℕ) :
    TopPair.{u}ᵒᵖ ⥤ ComposableArrows.ExactSequences AddCommGrpCat.{u} 5 :=
  HomologySequence.exactSequenceFunctorOfFamily (singularCochainPairSequence G)
    (singularCochainPairSequence_shortExact G) n (n + 1) rfl

/-- **The initial injection in the pair sequence.** For any pair $(X,A)$ and abelian group
$G$, the map $H^0(X,A;G)\to H^0(X;G)$ induced by inclusion of relative cochains is injective.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 199–200; §2.1, Theorem 2.16, p. 117. Injectivity at the
degree-zero endpoint is proved here. -/
theorem singularCohomologyPair_injective_zero (G : AddCommGrpCat.{u}) (P : TopPair.{u}) :
    Function.Injective (homologyMap ((singularCochainPairSequence G).obj (op P)).f 0) := by
  have := (singularCochainPairSequence_shortExact G (op P)).mono_f
  exact (AddCommGrpCat.mono_iff_injective _).mp
    (mono_homologyMap_of_mono_of_not_rel _ 0 (by simp))

/-- **Exactness at the three types of cohomology group of a pair.** For a topological pair
$(X,A)$, an abelian group $G$ and $n\ge 0$, the pair sequence is exact at $H^n(X;G)$,
$H^n(A;G)$ and $H^{n+1}(X,A;G)$, and $H^0(X,A;G)\to H^0(X;G)$ is injective.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 199–200; §2.1, Theorem 2.16, p. 117. Injectivity at the
degree-zero endpoint is proved here. -/
theorem singularCohomologyPair_exact (G : AddCommGrpCat.{u}) (P : TopPair.{u}) (n : ℕ) :
    let S := (singularCochainPairSequence G).obj (op P)
    let δ := ((singularCohomologyPairExactSequence G n).obj (op P)).obj.map' 2 3
    Function.Exact (homologyMap S.f n) (homologyMap S.g n) ∧
      Function.Exact (homologyMap S.g n) δ ∧
      Function.Exact δ (homologyMap S.f (n + 1)) ∧ Function.Injective (homologyMap S.f 0) := by
  let hs := singularCochainPairSequence_shortExact G (op P)
  exact ⟨(ShortComplex.ab_exact_iff_function_exact _).mp (hs.homology_exact₂ n),
    (ShortComplex.ab_exact_iff_function_exact _).mp (hs.homology_exact₃ n (n + 1) rfl),
    (ShortComplex.ab_exact_iff_function_exact _).mp (hs.homology_exact₁ n (n + 1) rfl),
    singularCohomologyPair_injective_zero G P⟩

/-- **Computing the connecting class of a subspace cocycle.** For a topological pair $(X,A)$,
an abelian group $G$, and $n\ge 0$, let $z$ be a degree-$n$ cocycle on $A$ and $t$ any
cochain on $X$ restricting to $z$. Then $dt$ comes from a relative cocycle $r$ and the
connecting homomorphism sends $[z]$ to $[r]$ in $H^{n+1}(X,A;G)$. This formula also holds
for additive families of cocycles and lifts parametrized by an abelian group $T$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 199–200, with the connecting construction of §2.1,
Theorem 2.16, pp. 116–118, for individual representatives. -/
theorem singularCohomologyPair_connecting_class (G : AddCommGrpCat.{u}) (P : TopPair.{u}) (n : ℕ)
    {T : AddCommGrpCat.{u}}
    (z : T ⟶ ((singularCochainPairSequence G).obj (op P)).X₃.X n)
    (t : T ⟶ ((singularCochainPairSequence G).obj (op P)).X₂.X n)
    (hz : z ≫ ((singularCochainPairSequence G).obj (op P)).X₃.d n (n + 1) = 0)
    (ht : t ≫ ((singularCochainPairSequence G).obj (op P)).g.f n = z) :
    let S := (singularCochainPairSequence G).obj (op P)
    let hS := singularCochainPairSequence_shortExact G (op P)
    ∃ (r : T ⟶ S.X₁.X (n + 1)) (hr : r ≫ S.X₁.d (n + 1) (n + 2) = 0),
      r ≫ S.f.f (n + 1) = t ≫ S.X₂.d n (n + 1) ∧
      S.X₃.liftCycles z (n + 1) (by simp) hz ≫ S.X₃.homologyπ n ≫ hS.δ n (n + 1) rfl =
        S.X₁.liftCycles r (n + 2) (by simp) hr ≫ S.X₁.homologyπ (n + 1) := by
  intro S hS
  have hs := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS (n + 1)
  have : Mono (S.map (HomologicalComplex.eval _ _ (n + 1))).f := hs.mono_f
  have ht' : t ≫ S.g.f n = z := ht
  have hker : (t ≫ S.X₂.d n (n + 1)) ≫ S.g.f (n + 1) = 0 := by
    rw [Category.assoc, ← S.g.comm, ← Category.assoc, ht']
    exact hz
  let r := hs.exact.lift (t ≫ S.X₂.d n (n + 1)) hker
  have hf : r ≫ S.f.f (n + 1) = t ≫ S.X₂.d n (n + 1) := hs.exact.lift_f _ _
  have : Mono S.f := hS.mono_f
  have hr : r ≫ S.X₁.d (n + 1) (n + 2) = 0 := by
    apply (cancel_mono (S.f.f (n + 2))).mp
    rw [Category.assoc, ← S.f.comm, ← Category.assoc, hf, Category.assoc, S.X₂.d_comp_d,
      comp_zero, zero_comp]
  exact ⟨r, hr, hf, hS.δ_eq n (n + 1) rfl z hz t ht r hf (n + 2) (by simp)⟩

end AlgebraicTopology
