/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.FreeGroupCohomology.Primitive
import Mathlib.Tactic

/-!
# Normal form modulo finitely supported vertex coboundaries
-/

@[expose] public noncomputable section
open scoped MonoidAlgebra
open groupCohomology
namespace FreeRegularCohomology
variable {S : Type} (s : S)
abbrev Other := {t : S // t ≠ s}
abbrev Coordinates := (Base S →₀ ℤ) × (Other s → ℤ[FreeGroup S])

private lemma origin_at (b : Base S) : point b.1 = point (atHeight s b 0) := by simp [atHeight]
lemma orbit_origin (x : Base S →₀ ℤ) : orbitSum s (origin x) = x := by
  suffices (orbitSum s).comp origin = AddMonoidHom.id _ from DFunLike.congr_fun this x
  apply Finsupp.addHom_ext; intro b n
  change orbitSum s (origin (Finsupp.single b n)) = Finsupp.single b n
  rw [origin_single, map_zsmul, origin_at s b, orbit_at, Finsupp.smul_single]; simp
lemma primitive_origin (x : Base S →₀ ℤ) : primitive s (origin x) = 0 := by
  suffices (primitive s).comp origin = 0 from DFunLike.congr_fun this x
  apply Finsupp.addHom_ext; intro b n
  change primitive s (origin (Finsupp.single b n)) = 0
  rw [origin_single, map_zsmul, origin_at s b]
  rw [primitive_at_zero, smul_zero]

def read : (S → ℤ[FreeGroup S]) →+ Coordinates s where
  toFun v := (orbitSum s (v s), fun t => v t.1 - D t.1 (primitive s (v s)))
  map_zero' := Prod.ext (map_zero _) (funext fun t => by simp)
  map_add' x y := Prod.ext (map_add _ _ _) (funext fun t => by
    change _ - D _ (primitive s (x s + y s)) = _
    rw [map_add, map_add]; change x _ + y _ - (_ + _) = (_ - _) + (_ - _); abel)

private lemma readKer : (read s).ker = (principal (Rep.leftRegular ℤ (FreeGroup S))).range := by
  ext v; change read s v = 0 ↔ ∃ x, principal (Rep.leftRegular ℤ (FreeGroup S)) x = v; constructor
  · intro h; refine ⟨primitive s (v s), funext fun t => ?_⟩
    change D t (primitive s (v s)) = v t; by_cases e : t = s
    · subst t; have hx := decompose s (v s)
      have hz : orbitSum s (v s) = 0 := congrArg Prod.fst h
      rwa [hz, map_zero, add_zero] at hx
    · have hz : v t - D t (primitive s (v s)) = 0 := congrArg (fun p => p.2 ⟨t, e⟩) h
      exact (sub_eq_zero.mp hz).symm
  · rintro ⟨x, rfl⟩; apply Prod.ext (orbit_D s x); funext t
    change D t.1 x - D t.1 (primitive s (D s x)) = 0; rw [primitive_D, sub_self]

private def sectionAt (p : Coordinates s) (t : S) : ℤ[FreeGroup S] := by
  classical
  exact if h : t = s then origin p.1 else p.2 ⟨t, h⟩
private lemma readSection (p : Coordinates s) : read s (sectionAt s p) = p := by
  classical
  have h : sectionAt s p s = origin p.1 := by simp [sectionAt]
  apply Prod.ext
  · change orbitSum s (sectionAt s p s) = _; rw [h, orbit_origin]
  · funext t; change sectionAt s p t.1 - D t.1 (primitive s (sectionAt s p s)) = _
    rw [h, primitive_origin, map_zero, sub_zero]; simp [sectionAt, t.2]

/-- **A marked generator gives explicit coordinates on first regular cohomology.**
For the free group $F(S)$ and $s\in S$, take one integer per left $s$-line, of finite
support, and one group-ring element for each other generator. The resulting additive group
is $H^1(F(S);\mathbb Z[F(S)])$. The first coordinate sums along lines; the others subtract
the coboundary of a finite primitive from the original generator values.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 5, printed p. 336. The marked coordinates and arbitrary generating set are derived
here. -/
@[no_expose] def regularIso : H1 (Rep.leftRegular ℤ (FreeGroup S)) ≃+ Coordinates s :=
  (classIso (Rep.leftRegular ℤ (FreeGroup S))).symm.trans
  ((QuotientAddGroup.quotientAddEquivOfEq (readKer s).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (read s) (fun p => ⟨_, readSection s p⟩)))

lemma regular_read (z : cocycles₁ (Rep.leftRegular ℤ (FreeGroup S))) :
    regularIso s (H1π _ z) = read s (values _ z) := by
  rw [← class_read]; unfold regularIso; rw [AddEquiv.trans_apply, AddEquiv.symm_apply_apply]; rfl

end FreeRegularCohomology
