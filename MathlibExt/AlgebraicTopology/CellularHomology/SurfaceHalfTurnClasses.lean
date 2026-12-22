/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.SurfaceHalfTurn
public import MathlibExt.Algebra.Homology.CyclicModuleHomology
import Mathlib.Tactic.Abel

/-!
# Marked homology coordinates for the polygonal half-turn

Two central loop classes are fixed, but their representatives behave differently. One uses
both crossing edges; the other can use either belt loop since their difference bounds a face.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace SurfaceHalfTurn

variable (g : ℕ)
abbrev Mark := Bool ⊕ (Fin g × Bool × Bool)
abbrev Middle := Mark g → ℤ

private abbrev coords : (n : ℕ) → ModuleCat ℤ
  | 0 | 2 => ModuleCat.of ℤ ℤ
  | 1 => ModuleCat.of ℤ (Middle g)
  | _ + 3 => ModuleCat.of ℤ (Fin 0 → ℤ)

private def pickEdge (x : Middle g) (k : Handle g) (e s : Bool) : ℤ := Fin.cases
  (if e then (if s then 0 else x (.inl true)) else x (.inl false))
  (fun j => x (.inr (j, e, s))) k

private abbrev encode : (n : ℕ) → coords g n →ₗ[ℤ] T g n
  | 0 => LinearMap.toSpanSingleton ℤ Pair (Pi.single false 1)
  | 1 => { toFun := fun x (k,e,s) => pickEdge g x k e s
           map_add' := by intro x y; ext ⟨k,e,s⟩; cases k using Fin.cases <;>
                            cases e <;> cases s <;> rfl
           map_smul' := by intro r x; ext ⟨k,e,s⟩; cases k using Fin.cases <;>
                             cases e <;> cases s <;> simp [pickEdge] }
  | 2 => LinearMap.toSpanSingleton ℤ Pair (fun _ => 1)
  | _ + 3 => LinearMap.id

@[expose] def readMiddle : E g →ₗ[ℤ] Middle g := LinearMap.pi fun i => match i with
  | .inl false => LinearMap.proj (0, false, false)
  | .inl true => (LinearMap.proj (0, true, false) : E g →ₗ[ℤ] ℤ) + LinearMap.proj (0, true, true)
  | .inr (k,e,s) => LinearMap.proj (k.succ, e, s)

private abbrev readAt : (n : ℕ) → T g n →ₗ[ℤ] coords g n
  | 0 => (LinearMap.proj false : Pair →ₗ[ℤ] ℤ) + LinearMap.proj true
  | 1 => readMiddle g
  | 2 => LinearMap.proj false
  | _ + 3 => LinearMap.id

private lemma next (n : ℕ) : (ComplexShape.down ℕ).next n = n - 1 := by
  cases n with
  | zero => exact ChainComplex.next_nat_zero
  | succ n => exact ChainComplex.next_nat_succ n

private lemma closed (n : ℕ) (x : coords g n) : (chains g).d n (n - 1) (encode g n x) = 0 := by
  match n with
  | 0 => rw [(chains g).shape 0 0 (by decide)]; rfl
  | 1 => rw [chains_d]; apply funext; intro s; cases s <;> exact sub_self _
  | 2 => rw [chains_d]; apply funext; rintro ⟨k,e,s⟩; change faceBoundary g (encode g 2 x) _ = 0
         rw [faceBoundary_apply]; split_ifs <;> first | rfl | exact sub_self _
  | j + 3 => have e : j + 3 - 1 = j + 2 := by omega
             rw [e, chains_d]; rfl

private lemma retraction (n : ℕ) (x : coords g n) : readAt g n (encode g n x) = x := by
  match n with
  | 0 => change (x : ℤ) * 1 + (x : ℤ) * 0 = x; simp
  | 1 => apply funext; intro i; rcases i with (b | ⟨k,e,s⟩)
         · cases b <;> first | rfl | exact add_zero _
         · rfl
  | 2 => change (x : ℤ) * 1 = x; exact mul_one _
  | _ + 3 => rfl

private lemma kills (n : ℕ) (y : T g (n + 1)) : readAt g n ((chains g).d (n + 1) n y) = 0 := by
  rw [chains_d]; match n with
  | 0 => change y (0,false,true) - y (0,false,false) + (y (0,false,false) - y (0,false,true)) = 0
         abel
  | 1 => apply funext; intro i; rcases i with (_ | ⟨k,e,s⟩)
         · rename_i b; cases b
           · exact (faceBoundary_apply g y 0 false false).trans (by
               change (if _ then _ else (0 : ℤ)) = 0; simp)
           · change faceBoundary g y (0,true,false) + faceBoundary g y (0,true,true) = 0
             simp [faceBoundary_apply]
         · exact (faceBoundary_apply g y k.succ e s).trans (by
             change (if _ then _ else (0 : ℤ)) = 0; simp)
  | 2 => rfl
  | _ + 3 => rfl

private lemma leftover (n : ℕ) (x : T g n) (hx : (chains g).d n (n - 1) x = 0) :
    ∃ y, (chains g).d (n + 1) n y = x - encode g n (readAt g n x) := by
  rw [chains_d]
  match n with
  | 0 => refine ⟨fun (k,e,s) => if k = 0 ∧ e = false ∧ s = false then x true else 0, ?_⟩
         ext s; cases s <;> simp [bd, readAt, encode, edgeBoundary, LinearMap.toSpanSingleton_apply]
  | 1 => have hc := congrFun hx false
         rw [chains_d] at hc
         change x (0,false,true) - x (0,false,false) = 0 at hc
         refine ⟨fun s => if s then 0 else x (0,true,true), ?_⟩
         ext ⟨k,e,s⟩; change faceBoundary g _ _ = _; rw [faceBoundary_apply]
         cases k using Fin.cases <;> cases e <;> cases s <;>
           simp [encode, pickEdge, readAt, readMiddle, sub_eq_zero.mp hc]
  | 2 => have e := congrFun hx (0,true,false); rw [chains_d] at e
         change faceBoundary g x _ = 0 at e; rw [faceBoundary_apply] at e
         have he : x true = x false := sub_eq_zero.mp e
         refine ⟨0, ?_⟩; ext s; cases s <;>
           simp [encode, readAt, he, bd, LinearMap.toSpanSingleton_apply] <;> rfl
  | _ + 3 => exact ⟨0, Subsingleton.elim ..⟩

private def classMap (n : ℕ) : coords g n →ₗ[ℤ] (chains g).homology n :=
  (chains g).moduleCatHomologyClass (next n) (encode g n) (closed g n)

private lemma class_read (n : ℕ) (x : T g n) (hx : (chains g).d n (n - 1) x = 0) :
    (chains g).homologyπ n ((chains g).moduleCatCyclesMk x _ (next n) hx) =
      classMap g n (readAt g n x) := by
  rw [classMap, moduleCatHomologyClass_apply,
    (chains g).moduleCat_homologyπ_eq_iff (ChainComplex.prev ..)]
  rw [iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk]; exact leftover g n x hx

private def chart (n : ℕ) : (chains g).homology n ≃ₗ[ℤ] coords g n :=
  (LinearEquiv.ofBijective (classMap g n) ⟨by
    apply (injective_iff_map_eq_zero _).mpr; intro x hx
    obtain ⟨z, hz⟩ := ((chains g).moduleCatHomologyClass_eq_zero_iff (next n) (encode g n)
      (closed g n) (ChainComplex.prev ..) x).mp hx
    exact (retraction g n x).symm.trans ((congrArg (readAt g n) hz.symm).trans (kills g n z)), by
    intro a; obtain ⟨x,hx,h⟩ := (chains g).exists_homologyπ_moduleCatCyclesMk_eq _ (next n) a
    exact ⟨readAt g n x, (class_read g n x hx).symm.trans h⟩⟩).symm

private lemma chart_cycle (n : ℕ) (x : T g n) (hx : (chains g).d n (n - 1) x = 0) :
    chart g n ((chains g).homologyπ n ((chains g).moduleCatCyclesMk x _ (next n) hx)) =
      readAt g n x := by
  rw [class_read]; exact (chart g n).apply_symm_apply _

/-- **Marked first homology of the two-sheeted surface polygon.** Two integer coordinates
record the common crossing coefficient and the sum of the belt coefficients. Each other
handle contributes its two oriented loops separately on each sheet. These coordinates
identify the first homology of the marked cellular complex with a free abelian group.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.C, Example 2C.4, printed pp. 181–182, for the genus-three loop
basis and the extension by handle pairs. The coordinates for arbitrary cycles are derived here. -/
def middleIso : (chains g).homology 1 ≃ₗ[ℤ] Middle g := chart g 1

lemma middleIso_cycle (x : E g) (hx : (chains g).d 1 0 x = 0) :
    middleIso g ((chains g).homologyπ 1 ((chains g).moduleCatCyclesMk x 0
      (ChainComplex.next_nat_succ 0) hx)) = readMiddle g x := chart_cycle g 1 x hx

@[expose] def swapMark : Mark g → Mark g
  | .inl b => .inl b
  | .inr (k,e,s) => .inr (k,e,!s)

abbrev middleAction := LinearMap.funLeft ℤ ℤ (swapMark g)

private abbrev action : (n : ℕ) → coords g n →ₗ[ℤ] coords g n
  | 1 => middleAction g
  | 0 | 2 | _ + 3 => LinearMap.id

private lemma read_flipped (n : ℕ) (v : coords g n) :
    readAt g n (cellsMap g n (encode g n v)) = action g n v := by
  match n with
  | 0 => change (v : ℤ) * 0 + (v : ℤ) * 1 = v; simp
  | 1 => apply funext; rintro (b | ⟨i,e,s⟩)
         · cases b
           · rfl
           · exact zero_add _
         · rfl
  | 2 => exact mul_one (v : ℤ)
  | _ + 3 => rfl

abbrev induced (n : ℕ) := (homologyMap (cellularRotation g) n).hom

private lemma read_action (n : ℕ) (z : (chains g).homology n) :
    chart g n (induced g n z) = action g n (chart g n z) := by
  obtain ⟨v,rfl⟩ := (chart g n).symm.surjective z
  rw [LinearEquiv.apply_symm_apply]
  change chart g n ((homologyMap (cellularRotation g) n).hom (classMap g n v)) = _
  rw [classMap, moduleCatHomologyClass_apply, homologyMap_homologyπ_moduleCatCyclesMk]
  exact (chart_cycle ..).trans (read_flipped g n v)

/-- **Two fixed first-homology coordinates and exchanged handle pairs.** The half-turn
fixes the crossing class and the class of either belt lift. For every other handle it
interchanges the two sheet coordinates of each of its two loop classes. This describes the
action on every integral class of the marked surface complex, not only its trace.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.C, Example 2C.4, printed pp. 181–182, for the genus-three loop basis
and its odd-genus extension. The crossing and belt coordinates of this polygon are derived here. -/
theorem middle_action (z : (chains g).homology 1) : middleIso g (induced g 1 z) =
    middleAction g (middleIso g z) := read_action g 1 z

/-- **Vertex and orientation coordinates of the lifted surface polygons.** The zeroth and
second integral homology groups of the marked cellular complex are each isomorphic to the
integers. The lower coordinate sums the vertex coefficients and the upper coordinate reads
the common coefficient of the two oriented faces.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.C, Example 2C.4, printed pp. 181–182, for the half-turn acting
trivially in these degrees. The cellular coordinates are derived here. -/
def endIsos : ((chains g).homology 0 ≃ₗ[ℤ] ℤ) × ((chains g).homology 2 ≃ₗ[ℤ] ℤ) :=
  (chart g 0, chart g 2)

lemma end_actions : induced g 0 = LinearMap.id ∧ induced g 2 = LinearMap.id :=
  ⟨LinearMap.ext fun z => (chart g 0).injective (read_action g 0 z),
   LinearMap.ext fun z => (chart g 2).injective (read_action g 2 z)⟩

lemma end_vertex (z : Pair) : (endIsos g).1 ((chains g).homologyπ 0
    ((chains g).moduleCatCyclesMk z 0 ChainComplex.next_nat_zero (by
      rw [(chains g).shape 0 0 (by decide)]; rfl))) = z false + z true := chart_cycle g 0 z _

lemma end_volume (z : Pair) (hz : (chains g).d 2 1 z = 0) : (endIsos g).2
    ((chains g).homologyπ 2 ((chains g).moduleCatCyclesMk z 1 (ChainComplex.next_nat_succ 1) hz)) =
      z false := chart_cycle g 2 z hz

lemma higher_zero (n : ℕ) : IsZero ((chains g).homology (n + 3)) := by
  apply ExactAt.isZero_homology; apply ExactAt.of_isZero
  exact ModuleCat.isZero_iff_subsingleton.mpr (inferInstanceAs (Subsingleton (Fin 0 → ℤ)))

end SurfaceHalfTurn
