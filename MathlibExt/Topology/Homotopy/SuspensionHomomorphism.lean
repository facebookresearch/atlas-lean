/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.AddCircle.Real
public import MathlibExt.Topology.Homotopy.LoopDegreeShift
import MathlibExt.Topology.Convenient.ProperQuotientProduct
import MathlibExt.Topology.Convenient.QuotientProduct

/-!
# The suspension homomorphism in cubical coordinates

We use the quotient of the interval cylinder that collapses both ends and the basepoint line
to a single point. The circle coordinate is written first. The unit sends a point to its
meridian loop. Composing its induced map with the loop-space degree shift gives the suspension
homomorphism, with its usual formula on representatives and naturality for based maps.

## References

* J. P. May, *A Concise Course in Algebraic Topology*, University of Chicago Press, 1999,
  author's revised online edition, Chapter 8, §§2, 7, pp. 57–58, 63, and Chapter 11, §2,
  p. 85. May uses compactly generated spaces and writes the interval coordinate last.
-/

public section

open ContinuousMap Topology HomotopyGroup
open scoped unitInterval Topology.Homotopy

namespace Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private def rim (x : X) (p : I × X) : Prop := p.1 = 0 ∨ p.1 = 1 ∨ p.2 = x

private def collapse (x : X) : Setoid (I × X) where
  r a b := a = b ∨ rim x a ∧ rim x b
  iseqv := ⟨fun _ ↦ Or.inl rfl, fun h ↦ h.elim (fun e ↦ .inl e.symm) (fun h ↦ .inr h.symm), by
    rintro a b c (rfl | ⟨ha, hb⟩) hc
    · exact hc
    · rcases hc with rfl | ⟨_, hc⟩
      · exact .inr ⟨ha, hb⟩
      · exact .inr ⟨ha, hc⟩⟩

/-- **Reduced suspension of a pointed space.** In the cylinder $I\times X$, identify both ends
and the entire segment $I\times\{x\}$ to one point, leaving all other points distinct. Give
the result the quotient topology; the identified point is its basepoint.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 8, §2, p. 57, for the reduced suspension in compactly generated spaces. -/
def ReducedSuspension (x : X) := Quotient (collapse x)

namespace ReducedSuspension

variable (x : X)

@[no_expose] instance instTopologicalSpace : TopologicalSpace (ReducedSuspension x) :=
  inferInstanceAs (TopologicalSpace (Quotient (collapse x)))

-- Project the cylinder to its quotient.
def proj (p : I × X) : ReducedSuspension x := Quotient.mk _ p

theorem isQuotientMap_proj : IsQuotientMap (proj x) := isQuotientMap_quotient_mk'

-- The common image of the collapsed cylinder ends and basepoint line.
def point : ReducedSuspension x := proj x (0, x)

omit [TopologicalSpace X] in
theorem proj_eq_iff (a b : I × X) : proj x a = proj x b ↔ a = b ∨
    (a.1 = 0 ∨ a.1 = 1 ∨ a.2 = x) ∧ (b.1 = 0 ∨ b.1 = 1 ∨ b.2 = x) := Quotient.eq

omit [TopologicalSpace X] in
@[simp] theorem proj_eq_point_iff (t : I) (z : X) :
    proj x (t, z) = point x ↔ t = 0 ∨ t = 1 ∨ z = x := by
  rw [point, proj_eq_iff]; simp [Prod.mk.injEq]; tauto

variable {x} {y : Y}

/-- **Suspending a based map.** A continuous map $f:(X,x)\to(Y,y)$ preserving basepoints
induces a continuous map of reduced suspensions by $[t,z]\mapsto[t,f(z)]$.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), Chapter 11, §2,
p. 85, for smashing with the identity on the circle. -/
def map (f : C(X, Y)) (h : f x = y) : C(ReducedSuspension x, ReducedSuspension y) := by
  let g : ReducedSuspension x → ReducedSuspension y := Quotient.map (Prod.map id f) (by
    rintro a b (rfl | ⟨ha, hb⟩)
    · exact .inl rfl
    · have hr {p : I × X} : rim x p → rim y (Prod.map id f p) := by
        rintro (h₀ | h₁ | h₂)
        · exact .inl h₀
        · exact .inr (.inl h₁)
        · exact .inr (.inr ((congrArg f h₂).trans h))
      exact .inr ⟨hr ha, hr hb⟩)
  exact ⟨g, (isQuotientMap_proj x).continuous_iff.mpr
    ((isQuotientMap_proj y).continuous.comp
      (continuous_fst.prodMk (f.continuous.comp continuous_snd)))⟩

@[simp] theorem map_proj (f : C(X, Y)) (h : f x = y) (t : I) (z : X) :
    map f h (proj x (t, z)) = proj y (t, f z) := congrArg (proj y) rfl

@[simp] theorem map_point (f : C(X, Y)) (h : f x = y) : map f h (point x) = point y := by
  rw [point, map_proj, proj_eq_point_iff]; exact .inl rfl

/-- **Unit of the loop-suspension adjunction.** A point $z$ determines the loop in the reduced
suspension that runs through the cylinder classes $(t,z)$ as $t$ goes from zero to one. At
the basepoint this is the constant loop.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 8, §7, p. 63, for the unit in compactly generated spaces. -/
@[expose] def meridian (x : X) : C(X, Path (point x) (point x)) where
  toFun z := { toFun t := proj x (t, z)
               continuous_toFun := (isQuotientMap_proj x).continuous.comp
                 (continuous_id.prodMk continuous_const)
               source' := (proj_eq_point_iff ..).mpr (.inl rfl)
               target' := (proj_eq_point_iff ..).mpr (.inr (.inl rfl)) }
  continuous_toFun := Path.continuous_uncurry_iff.mp
    ((isQuotientMap_proj x).continuous.comp continuous_swap)

@[simp] theorem meridian_apply (z : X) (t : I) : meridian x z t = proj x (t, z) := rfl

@[simp] theorem meridian_base (x : X) : meridian x x = Path.refl (point x) :=
  Path.ext (funext fun _ ↦ (proj_eq_point_iff ..).mpr (.inr (.inr rfl)))

/-- **The suspension homomorphism.** For $q\ge1$ the natural homomorphism
$\pi_q(X,x)\to\pi_{q+1}(\Sigma X,*)$ sends the class of a based cube $p$ to the class of
$(t,v)\mapsto[t,p(v)]$. It is the map induced by the meridian unit followed by the loop-space
degree isomorphism. Here the first coordinate is the suspension coordinate.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 11, §2, p. 85, and Chapter 8, §7, p. 63, for the suspension map and the unit in
compactly generated spaces. -/
noncomputable def suspensionHom (n : ℕ) (x : X) :
    π_ (n + 1) X x →* π_ (n + 2) (ReducedSuspension x) (point x) :=
  (loopDegreeMulEquiv n (point x)).toMonoidHom.comp
    (mapOfEqMonoidHom (meridian x) (meridian_base x))

-- The representative of suspension with the interval coordinate written first.
noncomputable def suspendCube {n : ℕ} (p : Ω^ (Fin n) X x) :
    Ω^ (Fin (n + 1)) (ReducedSuspension x) (point x) :=
  evalLoopCube (GenLoop.mapOfEq (meridian x) (meridian_base x) p)

@[simp] theorem suspendCube_apply {n : ℕ} (p : Ω^ (Fin n) X x) (v : I^(Fin (n + 1))) :
    suspendCube p v = proj x (v 0, p (v ∘ Fin.succ)) := by simp [suspendCube]

theorem suspensionHom_mk (n : ℕ) (p : Ω^ (Fin (n + 1)) X x) :
    suspensionHom n x ⟦p⟧ = ⟦suspendCube p⟧ :=
  loopDegreeEquiv_mk _

theorem suspensionHom_natural (n : ℕ) (f : C(X, Y)) (h : f x = y) (a : π_ (n + 1) X x) :
    mapOfEq (map f h) (map_point f h) (suspensionHom n x a) =
      suspensionHom n y (mapOfEq f h a) := by
  induction a using Quotient.inductionOn with | _ p =>
    simp only [suspensionHom_mk, mapOfEq_mk]
    apply congrArg Quotient.mk'; exact GenLoop.ext _ _ fun v ↦ map_proj f h (v 0) _

private def splitCube (n : ℕ) : (I^(Fin (n + 1))) ≃ₜ I × (I^(Fin n)) where
  toFun v := (v 0, v ∘ Fin.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv v := Fin.cons_self_tail v
  right_inv p := by apply Prod.ext <;> dsimp <;> simp
  continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)
  continuous_invFun := continuous_fst.finCons (A := fun _ ↦ I) continuous_snd

private theorem boundary_split {n : ℕ} (v : I^(Fin (n + 1))) :
    v ∈ Cube.boundary _ ↔ v 0 = 0 ∨ v 0 = 1 ∨ v ∘ Fin.succ ∈ Cube.boundary _ := by
  constructor
  · rintro ⟨i, hi⟩; cases i using Fin.cases with
    | zero => tauto
    | succ j => exact .inr (.inr ⟨j, hi⟩)
  · rintro (h | h | ⟨j, hj⟩)
    · exact ⟨0, .inl h⟩
    · exact ⟨0, .inr h⟩
    · exact ⟨j.succ, hj⟩

/-- **Suspending a cubical sphere presentation.** Suppose $p:I^q\to S$ is a quotient onto a
pointed space which collapses exactly the boundary to the basepoint and makes no other
identifications. Then $(t,v)\mapsto[t,p(v)]$ presents the reduced suspension of $S$ as the
quotient of $I^{q+1}$ collapsing exactly its boundary to the basepoint. Thus the same quotient
presentation can be used in the next suspension.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 11, §2, p. 85, for the sphere smash identification used in suspension. -/
theorem suspendCube_quotient {n : ℕ} (p : Ω^ (Fin n) X x) (hp : IsQuotientMap p)
    (hb : ∀ v, p v = x ↔ v ∈ Cube.boundary _)
    (hk : ∀ v w, p v = p w ↔ v = w ∨ v ∈ Cube.boundary _ ∧ w ∈ Cube.boundary _) :
    IsQuotientMap (suspendCube p) ∧ (∀ v, suspendCube p v = point x ↔ v ∈ Cube.boundary _) ∧
      ∀ v w, suspendCube p v = suspendCube p w ↔
        v = w ∨ v ∈ Cube.boundary _ ∧ w ∈ Cube.boundary _ := by
  refine ⟨?_, fun v ↦ ?_, fun v w ↦ ?_⟩
  · have he : (⇑(suspendCube p)) = proj x ∘ (Prod.map id (⇑p)) ∘ (splitCube n) :=
      funext (suspendCube_apply p)
    rw [he]; exact (isQuotientMap_proj x).comp (hp.prodMap_right.comp (splitCube n).isQuotientMap)
  · rw [suspendCube_apply, proj_eq_point_iff, hb, boundary_split]
  · rw [suspendCube_apply, suspendCube_apply, proj_eq_iff, Prod.mk.injEq, hk, hb, hb,
      boundary_split v, boundary_split w]
    constructor
    · rintro (⟨ht, hvw | h⟩ | h)
      · left; exact (splitCube n).injective (Prod.ext ht hvw)
      · tauto
      · tauto
    · rintro (rfl | h)
      · exact .inl ⟨rfl, .inl rfl⟩
      · exact .inr h

private abbrev wrap (t : I) : UnitAddCircle := ((t : ℝ) : UnitAddCircle)

private theorem wrap_surjective : Function.Surjective wrap := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  intro c; obtain ⟨v, hv, he⟩ := AddCircle.eq_coe_Ico c
  exact ⟨⟨v, hv.1, hv.2.le⟩, he⟩

private theorem wrap_zero_iff (t : I) : wrap t = 0 ↔ t = 0 ∨ t = 1 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  by_cases ht : t = 1
  · subst t; simp [wrap, AddCircle.coe_period]
  · have hi : (t : ℝ) ∈ Set.Ico 0 1 := ⟨t.2.1, lt_of_le_of_ne t.2.2 (fun e ↦ ht (Subtype.ext e))⟩
    rw [or_iff_left ht, wrap, AddCircle.coe_eq_zero_iff_of_mem_Ico hi]
    change t.val = (0 : I).val ↔ t = 0
    exact Subtype.ext_iff.symm

private theorem wrap_eq {t s : I} (he : wrap t = wrap s) : t = s ∨ wrap t = 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  by_cases h : wrap t = 0
  · exact .inr h
  · have hi (a : I) (ha : wrap a ≠ 0) : (a : ℝ) ∈ Set.Ico 0 (0 + 1) := by
      refine ⟨a.2.1, ?_⟩; rw [zero_add]
      exact lt_of_le_of_ne a.2.2 (fun e ↦ ha ((wrap_zero_iff a).mpr (.inr (Subtype.ext e))))
    exact .inl (Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (hi t h)
      (hi s (he ▸ h))).mp he))

/-- **Reduced suspension as a circle smash product.** For every based space $(X,x)$ there is a
quotient map from $S^1\times X$ onto the reduced suspension. The fiber over the basepoint is
the wedge, where the circle coordinate is zero or the space coordinate is $x$. All other
fibers are singletons. For the
circle $\mathbb R/\mathbb Z$, the pair $(t\bmod 1,z)$ maps to the cylinder class of $(t,z)$.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 8, §§1–2, p. 57, for the smash and cylinder models in compactly generated spaces. -/
theorem exists_circleSmashProjection (x : X) :
    ∃ q : C(UnitAddCircle × X, ReducedSuspension x), IsQuotientMap q ∧
      (∀ (t : I) (z : X), q (((t : ℝ) : UnitAddCircle), z) = proj x (t, z)) ∧
      (∀ a b, q a = q b ↔ a = b ∨ ((a.1 = 0 ∨ a.2 = x) ∧ (b.1 = 0 ∨ b.2 = x))) ∧
      ∀ a, q a = point x ↔ a.1 = 0 ∨ a.2 = x := by
  let f : C(I × X, UnitAddCircle × X) := ⟨Prod.map wrap id,
    ((AddCircle.continuous_mk' _).comp continuous_subtype_val).prodMap continuous_id⟩
  have hf : IsQuotientMap f := IsQuotientMap.prodMap_left_of_compact_to_t2
    ((AddCircle.continuous_mk' _).comp continuous_subtype_val) wrap_surjective
  let g : C(I × X, ReducedSuspension x) := ⟨proj x, (isQuotientMap_proj x).continuous⟩
  have hg : Function.FactorsThrough g f := by
    rintro ⟨t, a⟩ ⟨s, b⟩ h
    have he : wrap t = wrap s := congrArg Prod.fst h
    have hab : a = b := congrArg Prod.snd h; subst b
    rcases wrap_eq he with rfl | hw
    · rfl
    · apply (proj_eq_iff x _ _).mpr; right
      have ht := (wrap_zero_iff t).mp hw; have hs := (wrap_zero_iff s).mp (he ▸ hw)
      tauto
  let q := hf.lift g hg
  have hq (a : I × X) : q (f a) = proj x a :=
    DFunLike.congr_fun (hf.lift_comp g hg) a
  have hcomp : (q ∘ f) = proj x := funext hq
  refine ⟨q, hf.of_comp_isQuotientMap (hcomp.symm ▸ isQuotientMap_proj x),
    fun t z ↦ hq (t, z), ?_, ?_⟩
  · intro a b; obtain ⟨⟨t, z⟩, rfl⟩ := hf.surjective a; obtain ⟨⟨s, w⟩, rfl⟩ := hf.surjective b
    rw [hq, hq, proj_eq_iff]
    change _ ↔ (wrap t, z) = (wrap s, w) ∨ ((wrap t = 0 ∨ z = x) ∧ (wrap s = 0 ∨ w = x))
    simp only [Prod.mk.injEq, wrap_zero_iff]
    constructor
    · rintro (⟨rfl, rfl⟩ | h)
      · exact .inl ⟨rfl, rfl⟩
      · tauto
    · rintro (⟨he, rfl⟩ | h)
      · rcases wrap_eq he with rfl | ht
        · exact .inl ⟨rfl, rfl⟩
        · have ha := (wrap_zero_iff t).mp ht; have hb := (wrap_zero_iff s).mp (he ▸ ht); tauto
      · tauto
  · intro a; obtain ⟨⟨t, z⟩, rfl⟩ := hf.surjective a; rw [hq, proj_eq_point_iff]
    change _ ↔ wrap t = 0 ∨ z = x; rw [wrap_zero_iff]; tauto

end ReducedSuspension
end Topology
