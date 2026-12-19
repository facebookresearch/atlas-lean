/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChainComplex.IntegralBlocks.Bases
import Mathlib.Tactic

/-!
# Rank-one summands of a two-term complex in Smith coordinates
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace ChainComplex.AdjacentBlocks
universe u
variable {R : Type u} [CommRing R]
variable {U V : ModuleCat.{u} R} (f : U ⟶ V) [Mono f] {I : Type} {m : ℕ}
variable (b : Module.Basis.SmithNormalForm f.hom.range I m) (n : ℕ)

abbrev slot := Fin m ⊕ {i : I // i ∉ Set.range b.f}

private abbrev line {W : ModuleCat.{u} R} (w : W) :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R W w)

abbrev multiplier (a : R) : ModuleCat.of R R ⟶ ModuleCat.of R R :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R R a)

@[expose] def piece : slot f b → ChainComplex (ModuleCat.{u} R) ℕ
  | .inl j => double (multiplier (b.a j)) (step n)
  | .inr _ => (single (ModuleCat R) (.down ℕ) n).obj (ModuleCat.of R R)

private abbrev target := double f (step n)
private abbrev topIso := doubleXIso₀ f (step n)
private abbrev lowIso := doubleXIso₁ f (step n) (by omega)

private lemma line_comm (j : Fin m) : line (upperBasis f b j) ≫ f =
    multiplier (b.a j) ≫ line (b.bM (b.f j)) := by
  apply ModuleCat.hom_ext; apply LinearMap.ext_ring
  change f ((1 : R) • upperBasis f b j) = ((1 : R) * b.a j) • b.bM (b.f j)
  rw [one_smul, one_mul, upperBasis_boundary]

omit [Mono f] in
private lemma low_d (k : ℕ) (w : V) : (line w ≫ (lowIso f n).inv) ≫ (target f n).d n k = 0 := by
  rw [double_d_eq_zero₀ f (step n) n k (by omega), comp_zero]

private def pairLeg (j : Fin m) : double (multiplier (b.a j)) (step n) ⟶ target f n := by
  let a := line (upperBasis f b j)
  let c := line (b.bM (b.f j))
  apply mkHomFromDouble (step n) (by omega) (a ≫ (topIso f n).inv) (c ≫ (lowIso f n).inv)
  · rw [double_d f (step n) (by omega)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact (Category.assoc a f _).symm.trans ((congrArg (· ≫ (lowIso f n).inv)
      (line_comm f b j)).trans (Category.assoc ..))
  · intro k _; exact low_d f n k _

private def soloLeg (i : I) : (single (ModuleCat R) (.down ℕ) n).obj (ModuleCat.of R R) ⟶
    target f n := mkHomFromSingle (line (b.bM i) ≫ (lowIso f n).inv) (fun k _ => low_d f n k _)

/-- **Maps from the rank-one pieces of a two-term complex in Smith coordinates.**
Let $f:U\to V$ be an injective map of modules over a commutative ring $R$, with chosen Smith
bases of $f(U)$ and $V$. Put $U$ in degree $n+1$ and $V$ in degree $n$. A matched pair
with coefficient $a$ gives a chain map from $R\xrightarrow{a}R$ in those degrees. It sends
$1$ in the upper degree to the preimage of the chosen image vector, and $1$ in the lower
degree to the matched basis vector of $V$. An unmatched lower basis vector gives a chain
map from a single $R$ in degree $n$, sending $1$ to that vector.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.2, Exercise 43(b), printed p. 159. The maps for an arbitrary specified Smith basis over
a commutative ring are derived here. -/
def pieceLeg : ∀ j, piece f b n j ⟶ double f (step n)
  | .inl j => pairLeg f b n j
  | .inr i => soloLeg f b n i.val

lemma pair_upper (j : Fin m) : (pieceLeg f b n (.inl j)).f (n + 1) =
    (doubleXIso₀ (multiplier (b.a j)) (step n)).hom ≫
      ModuleCat.ofHom (LinearMap.toSpanSingleton R U (upperBasis f b j)) ≫
      (doubleXIso₀ f (step n)).inv :=
  by simp only [pieceLeg, pairLeg, mkHomFromDouble_f₀]; rfl

lemma pair_lower (j : Fin m) : (pieceLeg f b n (.inl j)).f n =
    (doubleXIso₁ (multiplier (b.a j)) (step n) (by omega)).hom ≫
      ModuleCat.ofHom (LinearMap.toSpanSingleton R V (b.bM (b.f j))) ≫
      (doubleXIso₁ f (step n) (by omega)).inv :=
  by simp only [pieceLeg, pairLeg, mkHomFromDouble_f₁]; rfl

lemma solo_lower (i : {i : I // i ∉ Set.range b.f}) : (pieceLeg f b n (.inr i)).f n =
    (singleObjXSelf (ComplexShape.down ℕ) n (ModuleCat.of R R)).hom ≫
      ModuleCat.ofHom (LinearMap.toSpanSingleton R V (b.bM i.val)) ≫
      (doubleXIso₁ f (step n) (by omega)).inv :=
  by simp only [pieceLeg, soloLeg, mkHomFromSingle_f]; rfl

end ChainComplex.AdjacentBlocks
