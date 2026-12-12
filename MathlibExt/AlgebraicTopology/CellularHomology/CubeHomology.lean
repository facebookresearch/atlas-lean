/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.CubeFacePairing
public import MathlibExt.Algebra.Homology.CyclicModuleHomology
public import Mathlib.Data.ZMod.Basic

/-!
# Homology of the two marked cube complexes

In the twisted complex the middle edge and the square opposite the last axis give the
order-two classes. Keep track of the images of cycle representatives under the isomorphisms.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex Matrix

namespace CubeFacePairing

private lemma straightBoundary (n : ℕ) : boundary false n = 0 := by
  match n with
  | 0 => exact ModuleCat.hom_ext (LinearMap.ext (boundary₁ false))
  | 1 => exact ModuleCat.hom_ext (LinearMap.ext fun x => by
      rw [boundary₂]; ext i; fin_cases i <;> rfl)
  | 2 => exact ModuleCat.hom_ext (LinearMap.ext fun x => by
      rw [boundary₃]; ext i; fin_cases i <;> rfl)
  | _ + 3 => rfl

private lemma straight_d (i j : ℕ) : (chains false).d i j = 0 := by
  by_cases h : i = j + 1
  · subst i; rw [chains_d, straightBoundary]
  · exact ChainComplex.of_d_ne _ _ h

/-- **Integral homology of the untwisted cube complex.** Every marked cell is a cycle and
no nonzero chain is a boundary. Thus the vertex and the volume each give one integer
coordinate in their degrees, the three edges and the three squares give three in each of
the two middle degrees, and higher groups vanish.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.39, printed pp. 142–143, for the cellular
calculation of the three-torus. -/
def straightHomology (n : ℕ) : (chains false).homology n ≅ Term n :=
  (ShortComplex.LeftHomologyData.ofZeros ((chains false).sc n) (straight_d ..)
    (straight_d ..)).homologyIso

/-- **The vertex class of the twisted cube.** Degree-zero integral homology in the marked
complex of the Klein bottle times a circle is infinite cyclic, with the sole vertex as basis.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.39, printed pp. 142–143, for the one-vertex complex.
The degree-zero identification is read from its zero edge boundary. -/
def twistedH₀ : (chains true).homology 0 ≅ ModuleCat.of ℤ ℤ := by
  have hf : (chains true).d 1 0 = 0 := by
    rw [chains_d]; exact ModuleCat.hom_ext (LinearMap.ext (boundary₁ true))
  exact (chains true).homologyIsoSc' 1 0 0 (ChainComplex.prev ..) ChainComplex.next_nat_zero ≪≫
    (ShortComplex.LeftHomologyData.ofZeros ((chains true).sc' 1 0 0) hf
      ((chains true).shape 0 0 (by decide))).homologyIso

private lemma edgeCycle (x : Triple) : (chains true).d 1 0 x = 0 := by
  rw [chains_d]; exact boundary₁ true x

def edgeClass : Triple →ₗ[ℤ] (chains true).homology 1 :=
  (chains true).moduleCatHomologyClass (n := 1) (m := 0) (ChainComplex.next_nat_succ 0)
    LinearMap.id edgeCycle

private lemma surjEdge : Function.Surjective edgeClass :=
  (chains true).moduleCatHomologyClass_surjective _ _ _ fun x _ => ⟨x, rfl⟩

private abbrev edgeRead : Triple →ₗ[ℤ] (ℤ × ℤ) × ZMod 2 :=
  ((LinearMap.proj 0).prod (LinearMap.proj 2)).prod
    ((Int.castAddHom (ZMod 2)).toIntLinearMap.comp (LinearMap.proj 1))

private lemma edgeKer (x : Triple) : edgeClass x = 0 ↔ edgeRead x = 0 := by
  rw [edgeClass, (chains true).moduleCatHomologyClass_eq_zero_iff _ _ _
    (p := 2) (ChainComplex.prev ..)]
  change (∃ y : Triple, (chains true).d 2 1 y = x) ↔ ((x 0, x 2), (x 1 : ZMod 2)) = 0
  rw [chains_d]; constructor
  · rintro ⟨y, rfl⟩; rw [boundary₂]; simp [show (2 : ZMod 2) = 0 by decide]
  · intro h
    have ha := congrArg (fun p : (ℤ × ℤ) × ZMod 2 => p.1.1) h
    have hc := congrArg (fun p : (ℤ × ℤ) × ZMod 2 => p.1.2) h
    have hb := congrArg Prod.snd h
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
    refine ⟨![k, 0, 0], ?_⟩; rw [boundary₂]; ext i; fin_cases i
    · exact ha.symm
    · exact hk.symm
    · exact hc.symm

private lemma ontoEdgeRead : Function.Surjective edgeRead := by
  rintro ⟨⟨a, c⟩, b⟩; obtain ⟨k, rfl⟩ := ZMod.intCast_surjective b; exact ⟨![a, k, c], rfl⟩

private def compare {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℤ U] [Module ℤ V] [Module ℤ W] (p : U →ₗ[ℤ] V) (q : U →ₗ[ℤ] W)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (h : ∀ x, p x = 0 ↔ q x = 0) : V ≃ₗ[ℤ] W :=
  (p.quotKerEquivOfSurjective hp).symm.trans
    ((Submodule.quotEquivOfEq _ _ (Submodule.ext h)).trans (q.quotKerEquivOfSurjective hq))

private lemma compare_apply {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℤ U] [Module ℤ V] [Module ℤ W] (p : U →ₗ[ℤ] V) (q : U →ₗ[ℤ] W)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (h : ∀ x, p x = 0 ↔ q x = 0) (x : U) : compare p q hp hq h (p x) = q x := by
  simp [compare]

/-- **First homology of the twisted cube in marked edge coordinates.** The first and third
edges give free integer coordinates, and the middle edge gives an independent coordinate
modulo two. In particular the middle edge itself, not their sum, represents the torsion class.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.39, printed p. 143, for the boundary and the group
of the Klein bottle times a circle. The ordered coordinate map is derived here. -/
def twistedH₁ : (chains true).homology 1 ≃ₗ[ℤ] (ℤ × ℤ) × ZMod 2 :=
  compare edgeClass edgeRead surjEdge ontoEdgeRead edgeKer

lemma twistedH₁_edge (x : Triple) : twistedH₁ (edgeClass x) = ((x 0, x 2), (x 1 : ZMod 2)) :=
  compare_apply ..

private def squareCycle : (ℤ × ℤ) →ₗ[ℤ] Triple :=
  LinearMap.pi ![0, LinearMap.fst ℤ ℤ ℤ, LinearMap.snd ℤ ℤ ℤ]

private lemma cycle_eq (x : ℤ × ℤ) : squareCycle x = ![0, x.1, x.2] := by
  ext i; fin_cases i <;> rfl

private lemma cycleClosed (x : ℤ × ℤ) : (chains true).d 2 1 (squareCycle x) = 0 := by
  rw [chains_d, boundary₂, cycle_eq]; ext i; fin_cases i <;> rfl

def squareClass : (ℤ × ℤ) →ₗ[ℤ] (chains true).homology 2 :=
  (chains true).moduleCatHomologyClass (n := 2) (m := 1) (ChainComplex.next_nat_succ 1)
    squareCycle cycleClosed

private lemma surjSquare : Function.Surjective squareClass := by
  apply (chains true).moduleCatHomologyClass_surjective
  intro x hx
  rw [chains_d, boundary₂] at hx
  have h := congrFun hx 1
  change 2 * x 0 = 0 at h
  refine ⟨(x 1, x 2), ?_⟩; rw [cycle_eq]; ext i; fin_cases i
  · change 0 = x 0; omega
  · rfl
  · rfl

private abbrev squareRead : (ℤ × ℤ) →ₗ[ℤ] ℤ × ZMod 2 :=
  (LinearMap.fst ℤ ℤ ℤ).prod ((Int.castAddHom (ZMod 2)).toIntLinearMap.comp (LinearMap.snd ℤ ℤ ℤ))

private lemma squareKer (x : ℤ × ℤ) : squareClass x = 0 ↔ squareRead x = 0 := by
  rw [squareClass, (chains true).moduleCatHomologyClass_eq_zero_iff _ _ _
    (p := 3) (ChainComplex.prev ..)]
  rw [chains_d, cycle_eq]; change (∃ y : ℤ, boundary true 2 y = ![0, x.1, x.2]) ↔
    (x.1, (x.2 : ZMod 2)) = 0
  constructor
  · rintro ⟨y, h⟩; rw [boundary₃] at h
    have ha := congrFun h 1; have hb := congrFun h 2
    refine Prod.ext ha.symm ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨y, hb.symm⟩)
  · intro h
    have ha := congrArg Prod.fst h; obtain ⟨k, hk⟩ :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg Prod.snd h)
    refine ⟨k, ?_⟩; rw [boundary₃]; ext i; fin_cases i
    · rfl
    · exact ha.symm
    · exact hk.symm

private lemma ontoSquareRead : Function.Surjective squareRead := by
  rintro ⟨a, b⟩; obtain ⟨k, rfl⟩ := ZMod.intCast_surjective b; exact ⟨(a, k), rfl⟩

/-- **Second homology of the twisted cube in marked square coordinates.** A square cycle
has zero coefficient on the square normal to the first axis. Its coefficient on the square
normal to the middle axis is a free integer, and that on the last square is taken modulo two.
These coordinates identify the group with the sum of an infinite and an order-two cyclic group.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.39, printed p. 143, for the boundaries and group.
The coordinate identification of the marked cycles is derived here. -/
def twistedH₂ : (chains true).homology 2 ≃ₗ[ℤ] ℤ × ZMod 2 :=
  compare squareClass squareRead surjSquare ontoSquareRead squareKer

lemma twistedH₂_square (b c : ℤ) : twistedH₂ (squareClass (b, c)) = (b, (c : ZMod 2)) :=
  compare_apply ..

lemma twistedH₂_cycle (x : Triple) (hx : (chains true).d 2 1 x = 0) :
    twistedH₂ ((chains true).homologyπ 2
      ((chains true).moduleCatCyclesMk x 1 (ChainComplex.next_nat_succ 1) hx)) =
        (x 1, (x 2 : ZMod 2)) := by
  have h := congrFun (show boundary true 1 x = 0 by rwa [← chains_d]) 1
  rw [boundary₂] at h
  have hz : x 0 = 0 := by change 2 * x 0 = 0 at h; omega
  rw [← twistedH₂_square]; congr 1
  rw [squareClass, HomologicalComplex.moduleCatHomologyClass_apply]
  congr 1; apply (chains true).moduleCat_iCycles_injective 2
  rw [iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk, cycle_eq]
  ext i; fin_cases i <;> first | rfl | exact hz

/-- **The twisted volume has no integral top homology class.** The only integral volume
chain with zero boundary in the marked complex of the Klein bottle times a circle is zero.
Consequently its degree-three homology vanishes.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.39, printed p. 143. -/
theorem twistedH₃ : IsZero ((chains true).homology 3) := by
  apply ((chains true).exactAt_iff_isZero_homology 3).mp
  apply ((chains true).exactAt_iff' 4 3 2 (ChainComplex.prev ..) (ChainComplex.next_nat_succ 2)).mpr
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro x hx; change (chains true).d 3 2 x = 0 at hx; rw [chains_d, boundary₃] at hx
  let v : ℤ := x
  have h : (2 : ℤ) * v = 0 := congrFun hx 2
  have hv : (0 : ℤ) = v := by omega
  exact ⟨0, (map_zero _).trans hv⟩

theorem above_three (t : Bool) (n : ℕ) : IsZero ((chains t).homology (n + 4)) := by
  apply HomologicalComplex.ExactAt.isZero_homology
  exact HomologicalComplex.ExactAt.of_isZero (ModuleCat.isZero_iff_subsingleton.mpr
    (inferInstanceAs (Subsingleton (Fin 0 → ℤ))))

end CubeFacePairing
