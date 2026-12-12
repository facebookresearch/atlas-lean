/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeHomology
public import MathlibExt.AlgebraicTopology.SingularHomology.Reduced
public import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# The reduced long exact sequence of a nonempty pair

The ordinary connecting homomorphism lands in the kernel of the augmentation. Restricting the
ordinary exact sequence to the reduced groups does not change the image in relative homology:
a point in the subspace lets us subtract off the augmentation without changing a relative class.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.1, pp. 117–118
  (the pair sequence, its boundary, and the reduced sequence). Page numbers here are those of
  that edition.
-/

public section

open CategoryTheory Limits

namespace AlgebraicTopology

local notation "Zc" => AddCommGrpCat.of ℤ
local notation "H" => singularHomologyFunctor AddCommGrpCat
local notation "HR" => reducedSingularHomologyFunctor AddCommGrpCat Zc
local notation "ιr" => reducedSingularHomologyι AddCommGrpCat Zc
local notation "ε" => singularHomologyAugmentation AddCommGrpCat Zc
local notation "jH" => singularHomologyPairQuotientMap AddCommGrpCat Zc
local notation "δH" => relativeSingularBoundary AddCommGrpCat Zc

private theorem map_augmentation (n : ℕ) {X Y : TopCat.{0}} (f : X ⟶ Y) :
    ((H n).obj Zc).map f ≫ (ε n).app Y = (ε n).app X := by
  change ((H n).obj Zc).map f ≫ ((H n).obj Zc).map _ = ((H n).obj Zc).map _
  rw [← Functor.map_comp, TopCat.isTerminalPUnit.hom_ext (f ≫ _) (TopCat.isTerminalPUnit.from X)]

private theorem ordinary_exact_i_j (P : TopPair.{0}) (n : ℕ) :
    Function.Exact (((H n).obj Zc).map P.map) (jH P n) :=
  (ShortComplex.ab_exact_iff_function_exact _).mp
    ((singularPairShortComplex_shortExact _ Zc P).homology_exact₂ n)

private theorem ordinary_exact_j_δ (P : TopPair.{0}) (n : ℕ) :
    Function.Exact (jH P (n + 1)) ((δH n).app P) :=
  (ShortComplex.ab_exact_iff_function_exact _).mp
    ((singularPairShortComplex_shortExact _ Zc P).homology_exact₃ (n + 1) n rfl)

private theorem ordinary_exact_δ_i (P : TopPair.{0}) (n : ℕ) :
    Function.Exact ((δH n).app P) (((H n).obj Zc).map P.map) :=
  (ShortComplex.ab_exact_iff_function_exact _).mp
    ((singularPairShortComplex_shortExact _ Zc P).homology_exact₁ (n + 1) n rfl)

private theorem exact_reduced_augmentation (X : TopCat.{0}) (n : ℕ) :
    Function.Exact ((ιr n).app X) ((ε n).app X) :=
  (ShortComplex.ab_exact_iff_function_exact _).mp
    (reducedSingularHomologyShortComplexObj_exact _ Zc n X)

private theorem reduced_ι_injective (X : TopCat.{0}) (n : ℕ) :
    Function.Injective ((ιr n).app X) := by
  apply (AddCommGrpCat.mono_iff_injective _).mp
  rw [← reducedSingularHomologyObjIso_hom_ι]
  infer_instance

/-- **Connecting map into reduced singular homology.** For a topological pair $(X,A)$ and
$n\ge 0$, the integral connecting homomorphism $H_{n+1}(X,A)\to\widetilde H_n(A)$ is the
ordinary boundary with its codomain restricted to the kernel of the augmentation.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, pp. 117–118, for the boundary and the reduced sequence when $A$ is
nonempty. -/
noncomputable def reducedRelativeSingularBoundary (P : TopPair.{0}) (n : ℕ) :
    (relativeSingularHomologyFunctor _ Zc (n + 1)).obj P ⟶ (HR n).obj P.snd :=
  kernel.lift _ ((δH n).app P) (by
    have h : (δH n).app P ≫ ((H n).obj Zc).map P.map = 0 :=
      (singularPairShortComplex_shortExact _ Zc P).δ_comp (n + 1) n rfl
    calc
      _ = (δH n).app P ≫ (((H n).obj Zc).map P.map ≫ (ε n).app P.fst) :=
        congrArg (fun t => (δH n).app P ≫ t) (map_augmentation n P.map).symm
      _ = ((δH n).app P ≫ ((H n).obj Zc).map P.map) ≫ (ε n).app P.fst := (Category.assoc ..).symm
      _ = 0 := by rw [h, zero_comp]) ≫ (reducedSingularHomologyObjIso _ Zc n P.snd).inv

@[reassoc (attr := simp)]
theorem reducedRelativeSingularBoundary_comp_ι (P : TopPair.{0}) (n : ℕ) :
    reducedRelativeSingularBoundary P n ≫ (ιr n).app P.snd = (δH n).app P := by
  rw [reducedRelativeSingularBoundary, ← reducedSingularHomologyObjIso_hom_ι]
  erw [Category.assoc, Iso.inv_hom_id_assoc, kernel.lift_ι]

private theorem range_reduced_toRelative (P : TopPair.{0}) (hA : Nonempty P.snd) (n : ℕ)
    (x : ((H n).obj Zc).obj P.fst) :
    ∃ y, (jH P n) (((ιr n).app P.fst) y) = (jH P n) x := by
  obtain ⟨a⟩ := hA
  let b : TopCat.of PUnit ⟶ P.snd := TopCat.ofHom (ContinuousMap.const _ a)
  let z := ((H n).obj Zc).map b ((ε n).app P.fst x)
  let u := ((H n).obj Zc).map P.map z
  have hb : ((H n).obj Zc).map b ≫ (ε n).app P.snd = 𝟙 _ := by
    change ((H n).obj Zc).map b ≫ ((H n).obj Zc).map _ = 𝟙 _
    rw [← Functor.map_comp, TopCat.isTerminalPUnit.hom_ext (b ≫ _) (𝟙 _)]
    exact ((H n).obj Zc).map_id _
  have hu : (ε n).app P.fst u = (ε n).app P.fst x :=
    (ConcreteCategory.congr_hom (map_augmentation n P.map) z).trans
      (ConcreteCategory.congr_hom hb ((ε n).app P.fst x))
  have hj : jH P n u = 0 := (ordinary_exact_i_j P n u).2 ⟨z, rfl⟩
  obtain ⟨y, hy⟩ := (exact_reduced_augmentation P.fst n (x - u)).1 (by
    change ((ε n).app P.fst).hom (x - u) = 0
    rw [map_sub, hu, sub_self])
  refine ⟨y, ?_⟩
  rw [hy]
  change (jH P n).hom (x - u) = _
  rw [map_sub, hj, sub_zero]

/-- **Reduced long exact sequence of a nonempty pair.** For a nonempty subspace $A$ of $X$,
the reduced integral singular homology groups of $A$ and $X$ and the relative groups of
$(X,A)$ form an exact sequence
$\cdots\to \widetilde H_n(A)\to\widetilde H_n(X)\to H_n(X,A)\to\widetilde H_{n-1}(A)\to\cdots$,
ending in $\widetilde H_0(X)\to H_0(X,A)\to 0$. The first arrow is induced by inclusion,
the second passes to relative homology, and the connecting map takes a relative cycle to
the class of its boundary in reduced homology.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, pp. 117–118 (boundary description and reduced homology sequence). -/
theorem reducedSingularHomology_pair_exact (P : TopPair.{0}) (hA : Nonempty P.snd) :
    let i (n : ℕ) := (HR n).map P.map
    let j (n : ℕ) := (ιr n).app P.fst ≫ jH P n
    let δ (n : ℕ) := reducedRelativeSingularBoundary P n
    (∀ n, Function.Exact (i n) (j n)) ∧
      (∀ n, Function.Exact (j (n + 1)) (δ n)) ∧
      (∀ n, Function.Exact (δ n) (i n)) ∧ Function.Surjective (j 0) := by
  intro i j δ
  have nat (n : ℕ) (a) : (ιr n).app P.fst (i n a) =
      ((H n).obj Zc).map P.map ((ιr n).app P.snd a) :=
    ConcreteCategory.congr_hom ((ιr n).naturality P.map) a
  have bd (n : ℕ) (c) : (ιr n).app P.snd (δ n c) = (δH n).app P c :=
    ConcreteCategory.congr_hom (reducedRelativeSingularBoundary_comp_ι P n) c
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n x
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := (ordinary_exact_i_j P n ((ιr n).app P.fst x)).1 hx
      have haz : (ε n).app P.snd a = 0 := by
        calc
          _ = (ε n).app P.fst (((H n).obj Zc).map P.map a) :=
            (ConcreteCategory.congr_hom (map_augmentation n P.map) a).symm
          _ = (ε n).app P.fst ((ιr n).app P.fst x) := congrArg _ ha
          _ = 0 := (exact_reduced_augmentation P.fst n _).2 ⟨x, rfl⟩
      obtain ⟨z, hz⟩ := (exact_reduced_augmentation P.snd n a).1 haz
      exact ⟨z, reduced_ι_injective P.fst n ((nat n z).trans ((congrArg _ hz).trans ha))⟩
    · rintro ⟨a, rfl⟩
      change jH P n ((ιr n).app P.fst (i n a)) = 0
      rw [nat]
      exact (ordinary_exact_i_j P n _).2 ⟨_, rfl⟩
  · intro n c
    have eqzero : δ n c = 0 ↔ (δH n).app P c = 0 := by
      exact ((map_eq_zero_iff ((ιr n).app P.snd).hom (reduced_ι_injective P.snd n)).symm).trans
        (congrArg (· = 0) (bd n c)).to_iff
    apply (eqzero.trans (ordinary_exact_j_δ P n c)).trans
    constructor
    · rintro ⟨x, rfl⟩
      exact range_reduced_toRelative P hA _ x
    · rintro ⟨x, rfl⟩
      exact ⟨_, rfl⟩
  · intro n a
    have eqzero : i n a = 0 ↔ ((H n).obj Zc).map P.map ((ιr n).app P.snd a) = 0 := by
      exact ((map_eq_zero_iff ((ιr n).app P.fst).hom (reduced_ι_injective P.fst n)).symm).trans
        (congrArg (· = 0) (nat n a)).to_iff
    apply (eqzero.trans (ordinary_exact_δ_i P n _)).trans
    exact ⟨fun ⟨c, hc⟩ => ⟨c, reduced_ι_injective P.snd n ((bd n c).trans hc)⟩,
      fun ⟨c, hc⟩ => ⟨c, (bd n c).symm.trans (congrArg ((ιr n).app P.snd) hc)⟩⟩
  · let S := (singularPairShortComplexFunctor _ Zc).obj P
    have he := singularPairShortComplex_shortExact _ Zc P
    have : Epi S.g := he.epi_g
    have hepi : Epi (jH P 0) :=
      HomologicalComplex.epi_homologyMap_of_epi_of_not_rel S.g 0 (by simp)
    intro c
    obtain ⟨x, rfl⟩ := (AddCommGrpCat.epi_iff_surjective _).mp hepi c
    exact range_reduced_toRelative P hA 0 x

end AlgebraicTopology
