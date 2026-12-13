/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.Coproducts
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Homology.Linear
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.Topology.Category.TopCat.Limits.Products

/-! # Vanishing transfer boundaries and the sheet-exchange obstruction for a trivial double cover -/

@[expose] public noncomputable section
open CategoryTheory Limits HomologicalComplex Topology
namespace AlgebraicTopology.TrivialDoubleTransfer
universe u
variable (X : TopCat.{u})

/- The two points have their discrete topology. Maps are on the product itself. -/
def sheet (b : Bool) : X ⟶ TopCat.of (X × Bool) :=
  TopCat.ofHom ((ContinuousMap.id X).prodMk (ContinuousMap.const X b))

local notation "π[" x "]" => TopCat.ofHom (ContinuousMap.fst : C(x × Bool, x))

def exchange : TopCat.of (X × Bool) ⟶ TopCat.of (X × Bool) :=
  TopCat.ofHom ((ContinuousMap.id X).prodMap ⟨Bool.not, continuous_of_discreteTopology⟩)

private def spaceCofan : IsColimit (BinaryCofan.mk (sheet X false) (sheet X true)) := by
  apply Nonempty.some
  apply (TopCat.binaryCofan_isColimit_iff _).mpr
  have eq (b : Bool) : Set.range (sheet X b) = Prod.snd ⁻¹' {b} := by
    ext ⟨x, v⟩; exact ⟨fun ⟨_, h⟩ => (congrArg Prod.snd h).symm, fun h => ⟨x, Prod.ext rfl h.symm⟩⟩
  have emb (b : Bool) : IsOpenEmbedding (sheet X b) :=
    ⟨isEmbedding_prodMkLeft b, eq b ▸ (isOpen_discrete _).preimage continuous_snd⟩
  change IsOpenEmbedding (sheet X false) ∧ IsOpenEmbedding (sheet X true) ∧ _
  refine ⟨emb _, emb _, ?_⟩
  change IsCompl (Set.range (sheet X false)) (Set.range (sheet X true))
  rw [← eq_compl_iff_isCompl, eq, eq]; ext ⟨x, v⟩; change v = false ↔ ¬ v = true; cases v <;> decide

variable (V : ModuleCat.{u} (ZMod 2))
private abbrev chains := (singularChainComplexFunctor.{u} (ModuleCat.{u} (ZMod 2))).obj V

private def chainsCofan : IsColimit (BinaryCofan.mk ((chains V).map (sheet X false))
    ((chains V).map (sheet X true))) := by
  letI : PreservesColimitsOfShape (Discrete WalkingPair) (chains V) :=
    preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.{u}) (chains V)
  exact mapIsColimitOfPreservesOfIsColimit (chains V) _ _ (spaceCofan X)

private lemma double_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (a : M) : a + a = 0 := by
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

private lemma sheet_proj (b : Bool) :
    (chains V).map (sheet X b) ≫ (chains V).map π[X] = 𝟙 _ :=
  ((chains V).map_comp _ _).symm.trans ((chains V).map_id X)

private lemma sheet_swap (b : Bool) :
    (chains V).map (sheet X b) ≫ (chains V).map (exchange X) = (chains V).map (sheet X (!b)) :=
  ((chains V).map_comp _ _).symm.trans (congrArg (chains V).map (TopCat.ext fun _ => rfl))

/- The two displayed lifts of a simplex differ exactly by their constant sheet label. -/
def sequence : ShortComplex (ChainComplex (ModuleCat.{u} (ZMod 2)) ℕ) :=
  let C := (singularChainComplexFunctor.{u} (ModuleCat.{u} (ZMod 2))).obj V
  ShortComplex.mk (C.map (sheet X false) + C.map (sheet X true))
    (C.map π[X]) (by rw [Preadditive.add_comp, sheet_proj, sheet_proj]; exact double_zero _)

/- The chosen chain section uses the first sheet. The complementary coordinate reads the second. -/
@[no_expose] def firstSheetSplitting : (sequence X V).Splitting := by
  let h := chainsCofan X V
  let a := (chains V).map (sheet X false)
  let b := (chains V).map (sheet X true)
  let r : (chains V).obj (TopCat.of (X × Bool)) ⟶ (chains V).obj X :=
    BinaryCofan.IsColimit.desc h (0 : (chains V).obj X ⟶ _) (𝟙 ((chains V).obj X))
  have ar : a ≫ r = 0 := BinaryCofan.IsColimit.inl_desc h _ _
  have br : b ≫ r = 𝟙 _ := BinaryCofan.IsColimit.inr_desc h _ _
  refine ⟨r, a, ?_, sheet_proj X V false, ?_⟩
  · change (a + b) ≫ r = 𝟙 ((chains V).obj X); rw [Preadditive.add_comp, ar, br, zero_add]
  · change r ≫ (a + b) + (chains V).map π[X] ≫ a = 𝟙 ((chains V).obj (TopCat.of (X × Bool)))
    apply BinaryCofan.IsColimit.hom_ext h
    · change a ≫ _ = a ≫ _
      rw [Preadditive.comp_add, ← Category.assoc, ar, zero_comp, zero_add, ← Category.assoc,
        sheet_proj, Category.id_comp, Category.comp_id]
    · change b ≫ _ = b ≫ _
      rw [Preadditive.comp_add, ← Category.assoc, br, Category.id_comp, ← Category.assoc,
        sheet_proj, Category.id_comp, Category.comp_id]
      rw [add_comm a b, add_assoc, double_zero, add_zero]

lemma firstSheetSplitting_section :
    let C := (singularChainComplexFunctor.{u} (ModuleCat.{u} (ZMod 2))).obj V
    (firstSheetSplitting X V).s = C.map (sheet X false) := by
  unfold firstSheetSplitting; rfl

/-- **The connecting maps of the trivial double-cover transfer sequence vanish.**
Let $X$ be a space and $V$ a vector space over $\mathbb F_2$. For the projection
$p:X\times\{0,1\}\to X$, the transfer sends each singular simplex to the sum of its lifts
in the two sheets. For every $n\ge0$ the connecting homomorphism
$H_{n+1}(X;V)\to H_n(X;V)$ of the resulting homology sequence is zero: either sheet gives a
chain section of $p_\#$. Thus the long exact sequence splits into short exact sequences.

Source: The computation with $\mathbb Z/2$ coefficients is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.B, Exercise 9, p. 177; the sequence and sum-of-lifts map are defined on pp. 174–175.
The same conclusion for a vector space over $\mathbb F_2$ is derived here. -/
theorem connecting_eq_zero (n : ℕ) : (firstSheetSplitting X V).shortExact.δ (n + 1) n rfl = 0 := by
  let S := sequence X V
  have e : SplitEpi (homologyMap S.g (n + 1)) :=
    ((firstSheetSplitting X V).map (homologyFunctor _ _ (n + 1))).splitEpi_g
  have := e.epi
  apply (cancel_epi (homologyMap S.g (n + 1))).mp
  exact ((firstSheetSplitting X V).shortExact.comp_δ (n + 1) n rfl).trans comp_zero.symm

private lemma projection_transfer : (sequence X V).g ≫ (sequence X V).f =
    𝟙 _ + (chains V).map (exchange X) := by
  let a := (chains V).map (sheet X false)
  let b := (chains V).map (sheet X true)
  apply BinaryCofan.IsColimit.hom_ext (chainsCofan X V)
  · change a ≫ (chains V).map π[X] ≫ (a + b) = a ≫ (𝟙 _ + (chains V).map (exchange X))
    rw [← Category.assoc, sheet_proj, Category.id_comp, Preadditive.comp_add,
      Category.comp_id, sheet_swap]; rfl
  · change b ≫ (chains V).map π[X] ≫ (a + b) = b ≫ (𝟙 _ + (chains V).map (exchange X))
    rw [← Category.assoc, sheet_proj, Category.id_comp, Preadditive.comp_add,
      Category.comp_id, sheet_swap]; exact add_comm _ _

lemma sheetSection (b : Bool) (n : ℕ) :
    let C := (singularChainComplexFunctor.{u} (ModuleCat.{u} (ZMod 2))).obj V
    homologyMap (C.map (sheet X b)) n ≫ homologyMap (C.map π[X]) n = 𝟙 _ := by
  intro C
  exact (homologyMap_comp (C.map (sheet X b)) (C.map π[X]) n).symm.trans
    ((congrArg (fun k => homologyMap k n) (sheet_proj X V b)).trans (homologyMap_id _ _))

/-- **Exchanging the sheets adds the transfer to any section on homology.**
Let $p:X\times\{0,1\}\to X$ be the trivial double cover, with exchange $e$ and transfer
$\tau_*$. Fix $n\ge0$ and an $\mathbb F_2$-vector space $V$. If a linear map
$s:H_n(X;V)\to H_n(X\times\{0,1\};V)$ satisfies $p_*s=1$, then
$e_*s=s+\tau_*$. This formula holds for every linear section, not just those induced by
the two sheet inclusions.

Source: Derived here for the transfer sequence posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.B, Exercise 9, p. 177, using the sum of the two lifts on pp. 174–175. -/
theorem exchange_section (n : ℕ) :
    let C := (singularChainComplexFunctor.{u} (ModuleCat.{u} (ZMod 2))).obj V
    ∀ s : (C.obj X).homology n ⟶ (C.obj (TopCat.of (X × Bool))).homology n,
      s ≫ homologyMap (C.map π[X]) n = 𝟙 _ → s ≫ homologyMap (C.map (exchange X)) n =
        s + homologyMap (C.map (sheet X false) + C.map (sheet X true)) n := by
  intro C s hs
  let H := homologyFunctor (ModuleCat.{u} (ZMod 2)) (.down ℕ) n
  let tau := C.map (sheet X false) + C.map (sheet X true)
  have norm : C.map π[X] ≫ tau = 𝟙 _ + C.map (exchange X) := projection_transfer X V
  have e := congrArg H.map norm
  have sum : H.map (𝟙 _ + C.map (exchange X)) = H.map (𝟙 _) + H.map (C.map (exchange X)) :=
    H.map_add
  rw [H.map_comp, sum, H.map_id] at e
  have a := congrArg (s ≫ ·) e
  change s ≫ homologyMap (C.map π[X]) n ≫ homologyMap tau n = s ≫
    (𝟙 ((C.obj (TopCat.of (X × Bool))).homology n) + homologyMap (C.map (exchange X)) n) at a
  rw [← Category.assoc, hs, Category.id_comp, Preadditive.comp_add, Category.comp_id] at a
  change _ = s + homologyMap tau n
  rw [a, ← add_assoc, double_zero, zero_add]

/-- **A section invariant under sheet exchange exists only in vanishing homology.**
Let $p:X\times\{0,1\}\to X$ be the trivial double cover, and let $e$ exchange its sheets.
In degree $n\ge0$ with coefficients in an $\mathbb F_2$-vector space $V$, there is a linear
section $s:H_n(X;V)\to H_n(X\times\{0,1\};V)$ of $p_*$ satisfying $e_*s=s$ if and only if
$H_n(X;V)=0$. Either sheet gives an ordinary section even when no invariant one exists.

Source: Derived here from the computation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.B, Exercise 9, p. 177. The equivariance obstruction is not part of the exercise. -/
theorem invariantSection_iff (n : ℕ) :
    let C := (singularChainComplexFunctor.{u} (ModuleCat.{u} (ZMod 2))).obj V
    (∃ s : (C.obj X).homology n ⟶ (C.obj (TopCat.of (X × Bool))).homology n,
      s ≫ homologyMap (C.map π[X]) n = 𝟙 _ ∧
      s ≫ homologyMap (C.map (exchange X)) n = s) ↔ IsZero ((C.obj X).homology n) := by
  intro C
  constructor
  · rintro ⟨s, h₁, h₂⟩
    let tau := C.map (sheet X false) + C.map (sheet X true)
    have e := exchange_section X V n s h₁
    change s ≫ homologyMap (C.map (exchange X)) n = s + homologyMap tau n at e
    rw [h₂] at e
    have a : homologyMap tau n = 0 := add_left_cancel (e.symm.trans (add_zero s).symm)
    have j : Mono (homologyMap tau n) :=
      ((firstSheetSplitting X V).map (homologyFunctor _ _ n)).mono_f
    apply (IsZero.iff_id_eq_zero _).mpr; apply (cancel_mono (homologyMap tau n)).mp
    rw [Category.id_comp, zero_comp, a]
  · intro h; exact ⟨0, h.eq_of_src _ _, zero_comp⟩

end AlgebraicTopology.TrivialDoubleTransfer
