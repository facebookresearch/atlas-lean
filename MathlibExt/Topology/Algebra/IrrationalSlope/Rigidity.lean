/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.IrrationalSlope.Coordinates
public import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Tactic

/-!
# Scalar rigidity on a dense additive subgroup of the real line
-/

public noncomputable section
open Set Function Topology
namespace Topology.IrrationalSlope

private lemma extend_add {H : AddSubgroup ℝ} (hd : Dense (H : Set ℝ)) (f : H →+ ℝ)
    (hf : Continuous f) : ∃ F : ℝ →+ ℝ, Continuous F ∧ ∀ x : H, F x = f x := by
  have dr : DenseRange (Subtype.val : H → ℝ) := by simpa [DenseRange] using hd
  have ui : IsUniformInducing (Subtype.val : H → ℝ) :=
    isUniformEmbedding_subtype_val.isUniformInducing
  have uf := uniformContinuous_addMonoidHom_of_continuous (f := f) hf
  let F := (ui.isDenseInducing dr).extend f
  have c : Continuous F := (uniformContinuous_uniformly_extend ui dr uf).continuous
  have agree (x : H) : F x = f x := uniformly_extend_of_ind ui dr uf x
  have plus (x y : ℝ) : F (x+y) = F x + F y := by
    apply dr.induction_on₂ (p := fun x y => F (x+y) = F x + F y) _ _ x y
    · exact isClosed_eq (c.comp (continuous_fst.add continuous_snd))
        ((c.comp continuous_fst).add (c.comp continuous_snd))
    · intro a b; change F ((a+b : H) : ℝ) = F a + F b; rw [agree,agree,agree,map_add]
  exact ⟨⟨⟨F,(agree (0:H)).trans (map_zero f)⟩,plus⟩,c,agree⟩

/-- **Continuous additive maps from a dense real subgroup to the real line are scalar maps.**
If $H$ is dense in the additive real line, with its subspace topology, an additive map
$H\to\mathbb R$ is continuous exactly when it is multiplication by a unique real scalar.
Neither the source nor the image is assumed closed.

Source: Derived here for the counterexample requested in the direct-product problem posed as
an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28, Problem 28.23x, printed p. 154.
The scalar classification is not part of the exercise. -/
theorem scalar_iff {H : AddSubgroup ℝ} (hd : Dense (H : Set ℝ)) (f : H →+ ℝ) :
    Continuous f ↔ ∃! c : ℝ, ∀ x : H, f x = c*x.val := by
  constructor
  · intro hf; obtain ⟨F,hF,agree⟩ := extend_add hd f hf
    have read (x : ℝ) : F x = F 1 * x := by
      simpa [smul_eq_mul,mul_comm] using map_real_smul F hF x (1:ℝ)
    refine ⟨F 1,fun x => (agree x).symm.trans (read x),?_⟩; intro d h
    have dr : DenseRange (Subtype.val : H → ℝ) := by simpa [DenseRange] using hd
    have eq : (fun x : ℝ => d*x) = F := dr.equalizer (continuous_const.mul continuous_id) hF
      (funext fun x => (h x).symm.trans (agree x).symm)
    simpa using congrFun eq 1
  · rintro ⟨c,h,_⟩; exact (funext h) ▸ (continuous_const.mul continuous_subtype_val)

lemma scalar_to_subgroup {H K : AddSubgroup ℝ} (hd : Dense (H : Set ℝ)) (f : H →+ K) :
    Continuous f ↔ ∃! c : ℝ, ∀ x : H, (f x : ℝ) = c*x.val := by
  rw [IsInducing.subtypeVal.continuous_iff]
  exact scalar_iff hd (K.subtype.comp f)

end Topology.IrrationalSlope
