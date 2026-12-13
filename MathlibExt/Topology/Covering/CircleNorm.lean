/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Algebra.Group.CompactOpen
public import Mathlib.Data.ZMod.QuotientGroup
public import MathlibExt.Topology.Covering.LiftingCriterion
public import MathlibExt.Topology.Covering.Lemmas
import Mathlib.Tactic

/-! # Winding of the circle-valued norm along a finite cover

Add a circle-valued function over the sheets. An open lifted arc need not have an integer
winding by itself; a whole cycle closes upstairs. The winding of the norm counts that closed
lift once, with no further factor for its length.
-/

public section
noncomputable section
open Set Function Topology Equiv
open scoped unitInterval

namespace CoverNorm

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
variable {M : Type*} [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M]

private def enumerate {x : B} (u : Set B) (h : p ⁻¹' u ≃ₜ u × (p ⁻¹' {x}))
    (pr : ∀ z, (h z).1.val = p z.val) (a : u) : (p ⁻¹' {x}) ≃ (p ⁻¹' { a.val }) where
  toFun
    i :=
    ⟨(h.symm (a, i)).val,
      (pr _).symm.trans
        (congrArg (fun y : u × (p ⁻¹' {x}) ↦ y.1.val) (h.apply_symm_apply _))⟩
  invFun z := (h ⟨z.val, show p z.val ∈ u from z.property.symm ▸ a.property⟩).2
  left_inv i := congrArg Prod.snd (h.apply_symm_apply (a, i))
  right_inv
    z := by
    let k : p ⁻¹' u := ⟨z.val, show p z.val ∈ u from z.property.symm ▸ a.property⟩
    have eq : (a, (h k).2) = h k :=
      Prod.ext (Subtype.ext ((pr k).trans z.property).symm) rfl
    apply Subtype.ext; change (h.symm (a, (h k).2)).val = z.val; rw [eq, h.symm_apply_apply]

private def sumAt (p : E → B) (f : E → M) (b : B) : M :=
  ∑ᶠ e : p ⁻¹' {b}, f e.val

private lemma sum_cont (hp : IsCoveringMap p) [∀ b, Finite (p ⁻¹' {b})] (f : C(E, M)) :
    Continuous (sumAt p f) := by
  classical
  rw [continuous_iff_continuousAt]; intro b
  obtain ⟨_, U, hb, ho, _, h, pr⟩ := hp b
  let _ := Fintype.ofFinite (p ⁻¹' {b})
  apply (ho.continuousOn_iff.mp _ hb); apply continuousOn_iff_continuous_domRestrict.mpr
  have eq (a : U) : sumAt p f a.val = ∑ i : p ⁻¹' {b}, f ((h.symm (a, i)).val) := by
    let _ := Fintype.ofFinite (p ⁻¹' { a.val }); rw [sumAt, finsum_eq_sum_of_fintype]
    exact ((enumerate U h pr a).sum_comp (fun z ↦ f z.val)).symm
  apply Continuous.congr _ (fun x ↦ (eq x).symm); apply continuous_finsetSum; intro i _
  exact
    f.continuous.comp
      (continuous_subtype_val.comp
        (h.symm.continuous.comp (continuous_id.prodMk continuous_const)))

def norm (hp : IsCoveringMap p) [∀ b, Finite (p ⁻¹' {b})] (f : C(E, M)) : C(B, M) :=
  ⟨sumAt p f, sum_cont hp f⟩

lemma norm_value (hp : IsCoveringMap p) [∀ b, Finite (p ⁻¹' {b})] (f : C(E, M)) (b : B) :
    norm hp f b = ∑ᶠ e : p ⁻¹' {b}, f e.val := by rfl

/-- **Summing a pulled-back map over a finite covering multiplies by the fibre size.**

Let $p:E\to B$ be a covering map with finite fibres, and let $h:B\to M$ be continuous, where
$M$ is a commutative monoid written additively with continuous addition. The norm of a
continuous map on $E$ is its sum over each fibre. At $b\in B$, the norm of $h\circ p$ equals
$|p^{-1}(b)|\,h(b)$, including the empty-fibre value $0$. The factor is local to the fibre and
need not be the same on different components.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §3.G, p. 321, for the finite-cover transfer obtained by summing
lifts of a singular simplex. The statement here about sums of values of a continuous map is
derived. -/
lemma norm_pull (hp : IsCoveringMap p) [∀ b, Finite (p ⁻¹' {b})] (h : C(B, M)) (b : B) :
    norm hp (h.comp ⟨p, hp.continuous⟩) b = Nat.card (p ⁻¹' {b}) • h b := by
  classical
  let _ := Fintype.ofFinite (p ⁻¹' {b})
  rw [norm_value, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  simp [ContinuousMap.comp_apply,
    show ∀ e : p ⁻¹' {b}, p e.val = b from fun e ↦ e.property]

private def towerFiber {Y : Type*} (q : Y → E) (b : B) :
    (Σ e : p ⁻¹' {b}, q ⁻¹' { e.val }) ≃ (p ∘ q) ⁻¹' {b} where
  toFun z := ⟨z.2.val, (congrArg p z.2.property).trans z.1.property⟩
  invFun z := ⟨⟨q z.val, z.property⟩, ⟨z.val, rfl⟩⟩
  left_inv := by rintro ⟨⟨e, he⟩, ⟨y, hy⟩⟩; change q y = e at hy; subst e; rfl
  right_inv _ := rfl

/-- **Fibre sums compose in a tower of finite covering maps.**

Let $Y\xrightarrow{q}E\xrightarrow{p}B$ be covering maps with finite fibres, and let $f:Y\to
M$ be continuous into an additive commutative monoid with continuous addition. Sum $f$ over
each $q$-fibre, then sum the resulting map over $p^{-1}(b)$. The result is the single sum of
$f(y)$ over all $y$ satisfying $p(q(y))=b$. The formula does not require the two covering
degrees to be constant.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §3.G, p. 321, for the finite-cover transfer obtained by summing
lifts of a singular simplex. The statement here about sums of values of a continuous map is
derived. -/
lemma tower_value {Y : Type*} [TopologicalSpace Y] {q : Y → E} (hp : IsCoveringMap p)
    (hq : IsCoveringMap q) [∀ b, Finite (p ⁻¹' {b})] [∀ e, Finite (q ⁻¹' {e})]
    (f : C(Y, M)) (b : B) : norm hp (norm hq f) b = ∑ᶠ y : (p ∘ q) ⁻¹' {b}, f y.val := by
  classical
  let _ := Fintype.ofFinite (p ⁻¹' {b})
  let _ (e : p ⁻¹' {b}) := Fintype.ofFinite (q ⁻¹' { e.val })
  let e := towerFiber (p := p) q b; let _ := Fintype.ofEquiv _ e
  simp only [norm_value, finsum_eq_sum_of_fintype]
  exact (Fintype.sum_sigma (fun z ↦ f (e z).val)).symm.trans (e.sum_comp (fun z ↦ f z.val))

private def pullFiber {Y : Type*} (s : Y → B) (y : Y) :
    (Function.Pullback.fst (f := s) (g := p) ⁻¹' {y}) ≃ p ⁻¹' {s y} where
  toFun z := ⟨z.val.snd, z.val.property.symm.trans (congrArg s z.property)⟩
  invFun z := ⟨⟨(y, z.val), z.property.symm⟩, rfl⟩
  left_inv z := Subtype.ext (Subtype.ext (Prod.ext z.property.symm rfl))
  right_inv _ := rfl

private lemma baseChange_value {Y : Type*} (s : Y → B) (hp : IsCoveringMap p)
    [∀ b, Finite (p ⁻¹' {b})] (f : C(E, M)) (y : Y) :
    norm hp f (s y) =
      ∑ᶠ z : (Function.Pullback.fst (f := s) (g := p) ⁻¹' {y}), f z.val.snd := by
  classical
  let e := pullFiber (p := p) s y; let _ := Fintype.ofFinite (p ⁻¹' {s y})
  let _ := Fintype.ofEquiv _ e.symm
  rw [norm_value, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact (e.sum_comp (fun z ↦ f z.val)).symm

/-! ## Increments of lifts to the real line -/

private abbrev π : ℝ →+ UnitAddCircle :=
  QuotientAddGroup.mk' (AddSubgroup.zmultiples 1)

private abbrev circleCover : IsCoveringMap π :=
  AddCircle.isCoveringMap_coe 1

private def angle (a : C(unitInterval, UnitAddCircle)) : C(unitInterval, ℝ) :=
  circleCover.liftPath a (AddCircle.equivIco 1 0 (a 0)).val (AddCircle.coe_equivIco ..).symm

private lemma angle_proj (a : C(unitInterval, UnitAddCircle)) : π ∘ angle a = a :=
  circleCover.liftPath_lifts ..

private def rise (a : C(unitInterval, UnitAddCircle)) : ℝ :=
  angle a 1 - angle a 0

private lemma rise_calc (a : C(unitInterval, UnitAddCircle)) (l : C(unitInterval, ℝ))
    (h : π ∘ l = a) : rise a = l 1 - l 0 := by
  let k := angle a 0 - l 0
  have hk : π k = 0 := by
    change π (_ - _) = 0; rw [map_sub]
    exact sub_eq_zero.mpr ((congrFun (angle_proj a) 0).trans (congrFun h 0).symm)
  let L := l + ContinuousMap.const _ k
  have eq : π ∘ L = a := by
    funext t; change π (l t + k) = a t; rw [map_add, hk, add_zero]
    exact congrFun h t
  have he :=
    circleCover.eq_of_comp_eq (angle a).continuous L.continuous
      ((angle_proj a).trans eq.symm) 0 (show angle a 0 = l 0 + (angle a 0 - l 0) by ring)
  change angle a 1 - angle a 0 = _; rw [congrFun he 1, congrFun he 0]
  change l 1 + k - (l 0 + k) = _; ring

private lemma rise_const (x : UnitAddCircle) :
    rise (ContinuousMap.const unitInterval x) = 0 := by
  let l : C(unitInterval, ℝ) := ContinuousMap.const _ (AddCircle.equivIco 1 0 x).val
  have h : π ∘ l = ContinuousMap.const unitInterval x :=
    funext fun _ ↦
      (show ((AddCircle.equivIco 1 0 x).val : UnitAddCircle) = x from
        AddCircle.coe_equivIco)
  rw [rise_calc _ l h]; exact sub_self _

private lemma rise_trans {a b d : UnitAddCircle} (c : Path a b) (e : Path b d) :
    rise (c.trans e).toContinuousMap = rise c.toContinuousMap + rise e.toContinuousMap := by
  let u := angle c.toContinuousMap; let v := angle e.toContinuousMap
  let k := u 1 - v 0
  have hk : π k = 0 := by
    change π (_ - _) = 0; rw [map_sub]; apply sub_eq_zero.mpr
    exact
      (congrFun (angle_proj c.toContinuousMap) 1).trans
        (c.target.trans
          (e.source.symm.trans (congrFun (angle_proj e.toContinuousMap) 0).symm))
  let P : Path (u 0) (u 1) := ⟨u, rfl, rfl⟩
  let Q : Path (u 1) (v 1 + k) :=
    ⟨v + ContinuousMap.const _ k, show v 0 + (u 1 - v 0) = u 1 by ring, rfl⟩
  have H : π ∘ (P.trans Q).toContinuousMap = c.trans e := by
    funext t; change π ((P.trans Q) t) = (c.trans e) t; simp only [Path.trans_apply]
    split_ifs with h
    · exact congrFun (angle_proj c.toContinuousMap) _
    · change π (v _ + k) = _; rw [map_add, hk, add_zero]
      exact congrFun (angle_proj e.toContinuousMap) _
  rw [rise_calc _ _ H]; change (P.trans Q) 1 - (P.trans Q) 0 = _
  rw [Path.source, Path.target]
  change v 1 + (u 1 - v 0) - u 0 = (u 1 - u 0) + (v 1 - v 0); ring

abbrev winding {X : Type*} [TopologicalSpace X] (f : C(X, UnitAddCircle)) {x : X}
    (c : Path x x) : ℤ :=
  AddCircle.windingNumber (.of (.mk (c.map f.continuous)))

private lemma winding_rise {X : Type*} [TopologicalSpace X] (f : C(X, UnitAddCircle))
    {x : X} (c : Path x x) : (winding f c : ℝ) = rise (f.comp c.toContinuousMap) := by
  let a := f.comp c.toContinuousMap
  simpa [winding, rise, a] using
    AddCircle.windingNumber_eq_div (c.map f.continuous) (angle a) (angle_proj a)

/-! ## Following all the sheets at once -/

variable (hp : IsCoveringMap p) {b : B} (c : Path b b)
local notation:max "perm" h:arg l:arg =>
  IsCoveringMap.monodromyPerm h _ (CategoryTheory.End.of (Path.Homotopic.Quotient.mk l))
def arc (e : p ⁻¹' {b}) : Path e.val ((perm hp c e).val) :=
  ⟨hp.liftPath c.toContinuousMap e.val (c.source.trans e.property.symm),
    hp.liftPath_zero .., rfl⟩

lemma arc_projects (e : p ⁻¹' {b}) (t : unitInterval) : p (arc hp c e t) = c t :=
  congrFun (hp.liftPath_lifts c.toContinuousMap e.val (c.source.trans e.property.symm)) t

private def initialPart (t : unitInterval) : Path b (c t) where
  toFun s := c (s * t)
  continuous_toFun := c.continuous.comp (continuous_id.mul continuous_const)
  source' := by simp
  target' := by simp

private def atTime (t : unitInterval) : (p ⁻¹' {b}) ≃ p ⁻¹' {c t} :=
  Equiv.ofBijective (hp.monodromy (.mk (initialPart c t))) (hp.monodromy_bijective _)

private lemma atTime_val (e : p ⁻¹' {b}) (t : unitInterval) :
    ((atTime hp c t) e).val = arc hp c e t := by
  let l : C(unitInterval, E) :=
    ⟨fun s ↦ arc hp c e (s * t),
      (arc hp c e).continuous.comp (continuous_id.mul continuous_const)⟩
  exact
    hp.monodromy_eq_apply_one (e := e) (Γ := l) (γ := initialPart c t)
        (funext fun s ↦ arc_projects hp c e (s * t))
        (by change arc hp c e (0 * t) = _; rw [zero_mul, Path.source]) |>.trans
      (by change arc hp c e (1 * t) = _; rw [one_mul])

private lemma all_arcs [∀ x, Finite (p ⁻¹' {x})] (f : C(E, UnitAddCircle)) :
    (winding (norm hp f) c : ℝ) =
      ∑ᶠ e : p ⁻¹' {b}, rise (f.comp (arc hp c e).toContinuousMap) := by
  classical
  let _ := Fintype.ofFinite (p ⁻¹' {b})
  let L (e : p ⁻¹' {b}) := angle (f.comp (arc hp c e).toContinuousMap)
  let S : C(unitInterval, ℝ) :=
    ⟨fun t ↦ ∑ e, L e t, continuous_finsetSum _ fun e _ ↦ (L e).continuous⟩
  have H : π ∘ S = (norm hp f).comp c.toContinuousMap := by
    funext t; let _ := Fintype.ofFinite (p ⁻¹' {c t})
    change π (∑ e, L e t) = norm hp f (c t)
    rw [map_sum, norm_value, finsum_eq_sum_of_fintype]
    refine
      Eq.trans (Finset.sum_congr rfl fun e _ ↦ ?_)
        ((atTime hp c t).sum_comp (fun e ↦ f e.val))
    rw [atTime_val]; exact congrFun (angle_proj _) t
  rw [winding_rise, rise_calc _ _ H, finsum_eq_sum_of_fintype]
  change (∑ e, L e 1) - (∑ e, L e 0) = ∑ e, (L e 1 - L e 0); rw [Finset.sum_sub_distrib]

/-! ## One closed lift per cycle -/

private abbrev iter {α : Type*} (turn : Equiv.Perm α) (n : ℕ) (e : α) :=
  (turn^[n]) e

private abbrev orb {α : Type*} (turn : Equiv.Perm α) (e : α) :=
  MulAction.orbit (Subgroup.zpowers turn) e

private def travel (e : p ⁻¹' {b}) : (k : ℕ) → Path e.val (iter (perm hp c) k e).val
  | 0 => Path.refl e.val
  | k + 1 =>
    ((travel e k).trans (arc hp c (iter (perm hp c) k e))).cast rfl
      (congrArg Subtype.val (Function.iterate_succ_apply' (perm hp c) k e))

local notation:max "Cycles" A:arg v:arg => MulAction.orbitRel.Quotient (Subgroup.zpowers v) A
def closedLift (e : p ⁻¹' {b}) : Path e.val e.val :=
  (travel hp c e (minimalPeriod (perm hp c) e)).cast rfl
    (congrArg Subtype.val (isPeriodicPt_minimalPeriod (perm hp c) e).eq.symm)

private lemma travel_rise (f : C(E, UnitAddCircle)) (e : p ⁻¹' {b}) (k : ℕ) :
    rise (f.comp (travel hp c e k).toContinuousMap) =
      ∑ j ∈ Finset.range k,
        rise (f.comp (arc hp c (iter (perm hp c) j e)).toContinuousMap) := by
  induction k with
  | zero =>
    rw [show f.comp (travel hp c e 0).toContinuousMap = ContinuousMap.const _ (f e.val) from
        ContinuousMap.ext fun _ ↦ rfl,
      rise_const]
    simp
  | succ k ih =>
    change
      rise
          (((travel hp c e k).trans (arc hp c (iter (perm hp c) k e))).map
              f.continuous).toContinuousMap =
        _
    rw [Path.map_trans, rise_trans, Finset.sum_range_succ]; rw [← ih]; rfl

private def indexOrbit {α : Type*} [Finite α] (v : Equiv.Perm α) (e : α) :
    Fin (minimalPeriod v e) ≃ orb v e :=
  let _ : NeZero (minimalPeriod v e) := MulAction.minimalPeriod_pos v e
  (ZMod.finEquiv _).toEquiv.trans (MulAction.orbitZPowersEquiv v e).symm

private lemma finResidue (m : ℕ) [NeZero m] (i : Fin m) :
    ZMod.finEquiv m i = (i.val : ZMod m) := by
  cases m with
  | zero => exact isEmptyElim i
  | succ n => exact (ZMod.natCast_zmod_val (n := n + 1) (i : ZMod (n + 1))).symm

private lemma indexOrbit_val {α : Type*} [Finite α] (v : Equiv.Perm α) (e : α)
    (i : Fin (minimalPeriod v e)) : (indexOrbit v e i).val = iter v i.val e := by
  let m := minimalPeriod v e; let _ : NeZero m := MulAction.minimalPeriod_pos v e
  change ((MulAction.orbitZPowersEquiv v e).symm (ZMod.finEquiv m i)).val = _
  rw [finResidue]
  have eq := congrArg Subtype.val (MulAction.orbitZPowersEquiv_symm_apply' v e (i.val : ℤ))
  calc
    _ = (v ^ (i.val : ℤ)) e := by
      change
        ((MulAction.orbitZPowersEquiv v e).symm ((i.val : ℕ) : ZMod m)).val =
          (v ^ (i.val : ℤ)) e
      simpa [MulAction.subgroup_smul_def, Equiv.Perm.smul_def] using eq
    _ = _ := by rw [zpow_natCast, Equiv.Perm.coe_pow]

private lemma one_cycle [Finite (p ⁻¹' {b})] (f : C(E, UnitAddCircle)) (e : p ⁻¹' {b}) :
    (winding f (closedLift hp c e) : ℝ) =
      ∑ᶠ v : orb (perm hp c) e, rise (f.comp (arc hp c v.val).toContinuousMap) := by
  classical
  let turn := perm hp c; let _ := Fintype.ofFinite (orb turn e)
  rw [winding_rise]
  change rise (f.comp (travel hp c e (minimalPeriod turn e)).toContinuousMap) = _
  rw [travel_rise, ← Fin.sum_univ_eq_sum_range, finsum_eq_sum_of_fintype]
  calc
    _ =
        ∑ i : Fin (minimalPeriod turn e),
          rise (f.comp (arc hp c (indexOrbit turn e i).val).toContinuousMap) :=
      by apply Finset.sum_congr rfl; intro i _; rw [indexOrbit_val]
    _ = _ :=
      (indexOrbit turn e).sum_comp (fun v ↦ rise (f.comp (arc hp c v.val).toContinuousMap))

/-- **The winding of one lifted cycle is the sum of its real arc increments.**

Let $p:E\to B$ be a covering map with finite fibre over $b$. Follow a loop $c$ at $b$ starting
at each sheet. Its endpoint permutation partitions that fibre into cycles. For one cycle $O$
containing $e$, concatenate the lifted arcs in forward order, starting at $e$ and stopping at
its first return. For a continuous $f:E\to\mathbb R/\mathbb Z$, choose any continuous real
lift $L_v$ of $f$ on the single arc starting at each $v\in O$. The winding of $f$ on the
closed lift, viewed as a real number, equals $\sum_{v\in O}(L_v(1)-L_v(0))$. No agreement of
the initial real values on different sheets is required.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.3, pp. 68–69, for the permutation of sheets given by endpoints
of lifts, and §3.G, p. 321, for summing lifts in singular-chain transfer. The winding formula
is derived here. -/
lemma cycle_increments [Finite (p ⁻¹' {b})] (f : C(E, UnitAddCircle)) (e : p ⁻¹' {b})
    (L : (v : MulAction.orbit (Subgroup.zpowers (perm hp c)) e) → C(unitInterval, ℝ))
    (hL : ∀ v t, (L v t : UnitAddCircle) = f (arc hp c v.val t)) :
    (winding f (closedLift hp c e) : ℝ) = ∑ᶠ v, (L v 1 - L v 0) := by
  classical
  let _ := Fintype.ofFinite (orb (perm hp c) e)
  rw [one_cycle, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun v _ ↦ rise_calc _ (L v) (funext (hL v))

lemma cycle_independent [Finite (p ⁻¹' {b})] (f : C(E, UnitAddCircle))
    (e e' : p ⁻¹' {b}) (h : e' ∈ MulAction.orbit (Subgroup.zpowers (perm hp c)) e) :
    winding f (closedLift hp c e') = winding f (closedLift hp c e) := by
  apply Int.cast_injective (α := ℝ); rw [one_cycle, one_cycle]
  have he : orb (perm hp c) e' = orb (perm hp c) e := MulAction.orbit_eq_iff.mpr h
  exact
    congrArg
      (fun S : Set (p ⁻¹' {b}) ↦ ∑ᶠ v : S, rise (f.comp (arc hp c v.val).toContinuousMap))
      he

/-- **The winding of a finite-cover norm is the sum of the closed-cycle windings.**

Let $p:E\to B$ be a covering map with finite fibres and $f:E\to T=\mathbb R/\mathbb Z$
continuous. Its norm at $b$ is the sum of $f$ over $p^{-1}(b)$. For a loop $c$ at $b$, take
the permutation sending each sheet to the endpoint of its lift. From one sheet in each cycle
$O$, follow $c$ repeatedly until that sheet first returns, forming a closed path $\widetilde
c_O$ in $E$. The winding of the norm along $c$ equals $\sum_O
\operatorname{wind}(f\circ\widetilde c_O)$. A fixed sheet counts as a one-element cycle. A
longer cycle also contributes once: its length is already the number of traversals in its
closed lift.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.3, pp. 68–69, for the permutation of sheets given by endpoints
of lifts, and §3.G, p. 321, for summing lifts in singular-chain transfer. The winding formula
is derived here. -/
theorem cycle_formula [∀ x, Finite (p ⁻¹' {x})] (f : C(E, UnitAddCircle)) :
    winding (norm hp f) c =
      ∑ᶠ q : Cycles (p ⁻¹' {b}) (perm hp c), winding f (closedLift hp c q.out) := by
  classical
  let turn := perm hp c; let _ := Fintype.ofFinite (p ⁻¹' {b})
  let _ := Fintype.ofFinite (Cycles (p ⁻¹' {b}) turn)
  let _ (q : Cycles (p ⁻¹' {b}) turn) := Fintype.ofFinite (orb turn q.out)
  let F (e : p ⁻¹' {b}) := rise (f.comp (arc hp c e).toContinuousMap)
  rw [finsum_eq_sum_of_fintype]; apply Int.cast_injective (α := ℝ)
  rw [all_arcs, Int.cast_sum]
  simp_rw [one_cycle]; simp only [finsum_eq_sum_of_fintype]
  let H := MulAction.selfEquivSigmaOrbits (Subgroup.zpowers turn) (p ⁻¹' {b})
  change ∑ e, F e = ∑ q : Cycles (p ⁻¹' {b}) turn, ∑ j : orb turn q.out, F j.val
  exact (H.symm.sum_comp F).symm.trans (Fintype.sum_sigma (fun z ↦ F (H.symm z)))

private def repeated (x : B) (c : Path x x) : ℕ → Path x x
  | 0 => Path.refl x
  | n + 1 => (repeated x c n).trans c

private lemma project_travel (e : p ⁻¹' {b}) (k : ℕ) :
    p ∘ (travel hp c e k) = repeated b c k := by
  induction k with
  | zero => exact funext fun _ ↦ e.property
  | succ k ih =>
    funext t
    change
      p (((travel hp c e k).trans (arc hp c (iter (perm hp c) k e))) t) =
        ((repeated b c k).trans c) t
    simp only [Path.trans_apply]; split_ifs
    · exact congrFun ih _
    · exact arc_projects hp c _ _

private lemma repeat_power (x : B) (c : Path x x) (k : ℕ) :
    ((.of (.mk (repeated x c k)) : FundamentalGroup B x)) =
      ((.of (.mk c) : FundamentalGroup _ _)) ^ k := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih => rw [pow_succ', ← ih]; rfl

lemma projects_power (e : p ⁻¹' {b}) :
    FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.property (.of (.mk (closedLift hp c e))) =
      ((.of (.mk c) : FundamentalGroup _ _)) ^ (minimalPeriod (perm hp c) e) := by
  let f : C(E, B) := ⟨p, hp.continuous⟩
  let l := closedLift hp c e; let k := minimalPeriod (perm hp c) e
  have eq : ((l.map hp.continuous).cast e.property.symm e.property.symm) = repeated b c k :=
    Path.ext (project_travel hp c e k)
  calc
    _ =
        .of
          ((Path.Homotopic.Quotient.map (.mk l) f).cast e.property.symm e.property.symm) :=
      FundamentalGroup.mapOfEq_apply f e.property _
    _ = .of (.mk (repeated b c k)) := by rw [← eq]; rfl
    _ = _ := repeat_power b c k

private lemma norm_lift_iff {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (f : C(X, UnitAddCircle)) (x : X) :
    (∃ L : C(X, ℝ), ∀ z, π (L z) = f z) ↔ ∀ c : Path x x, winding f c = 0 := by
  let a := (AddCircle.equivIco 1 0 (f x)).val; have ha : π a = f x := AddCircle.coe_equivIco
  constructor
  · rintro ⟨L, hl⟩ c; apply Int.cast_injective (α := ℝ)
    rw [Int.cast_zero, winding_rise,
      rise_calc (f.comp c.toContinuousMap) (L.comp c.toContinuousMap)
        (funext fun t ↦ hl (c t))]
    change L (c 1) - L (c 0) = 0; rw [c.source, c.target, sub_self]
  · intro h
    have le :
      (FundamentalGroup.map f x).range ≤
        (FundamentalGroup.mapOfEq ⟨π, circleCover.continuous⟩ ha).range := by
      rintro _ ⟨g, rfl⟩; obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
      obtain rfl : g = .of (.mk c) := CategoryTheory.End.ext hc.symm
      have eq : FundamentalGroup.map f x (.of (.mk c)) = 1 := by
        apply (AddCircle.windingNumberIso (f x)).injective; rw [map_one]
        exact Multiplicative.toAdd.injective (h c)
      rw [eq]; exact Subgroup.one_mem _
    obtain ⟨l, _, hl⟩ := (circleCover.exists_lift_iff_range_map_le ha).mpr le
    exact ⟨l, congrFun hl⟩

/-- **A circle-valued norm lifts to the real line exactly when every cycle sum vanishes.**

Suppose $B$ is path connected and locally path connected, $p:E\to B$ is a covering map with
finite fibres, and $f:E\to\mathbb R/\mathbb Z$ is continuous. Fix $b\in B$. The fibrewise sum
of $f$ admits a continuous real lift on $B$ if and only if the following holds for every loop
at $b$: for each cycle of its endpoint permutation, follow the loop from one sheet until its
first return and take the winding of $f$ along that closed lift. The sum of these integers
must be zero. Individual cycle windings are not required to vanish.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.3, Proposition 1.33, pp. 61–62, for the covering-lift
criterion, and §3.G, p. 321, for singular transfer as a sum of lifts. The criterion for the
circle-valued norm is derived here. -/
theorem norm_lifts_iff [PathConnectedSpace B] [LocallyPathConnectedSpace B]
    [∀ x, Finite (p ⁻¹' {x})] (f : C(E, UnitAddCircle)) (b : B) :
    (∃ L : C(B, ℝ), ∀ z, (L z : UnitAddCircle) = norm hp f z) ↔
      ∀ c : Path b b,
        (∑ᶠ q : Cycles (p ⁻¹' {b}) (perm hp c), winding f (closedLift hp c q.out)) = 0 :=
  by exact (norm_lift_iff (norm hp f) b).trans (by simp_rw [cycle_formula])

/-! ## Base change, towers and addition -/

section Functorial
variable {Y : Type*} [TopologicalSpace Y]
private def graph (s : C(Y, B)) : { z : Y × B // s z.1 = z.2 } ≃ₜ Y where
  toFun z := z.val.1
  invFun y := ⟨(y, s y), rfl⟩
  left_inv z := Subtype.ext (Prod.ext rfl z.property)
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk s.continuous).subtype_mk _

include hp in
private lemma pull_cover (s : C(Y, B)) :
    IsCoveringMap (Function.Pullback.fst (f := (s : Y → B)) (g := p)) :=
  (((Homeomorph.refl Y).isCoveringMap.prodMap hp).restrictPreimage
        {z | s z.1 = z.2}).homeomorph_comp
    (graph s)

omit [TopologicalSpace E] in
private lemma finite_pull (s : C(Y, B)) [∀ b, Finite (p ⁻¹' {b})] (y : Y) :
    Finite (Function.Pullback.fst (f := (s : Y → B)) (g := p) ⁻¹' {y}) :=
  Finite.of_equiv _ (pullFiber (p := p) s y).symm

def baseChange [∀ b, Finite (p ⁻¹' {b})] (s : C(Y, B)) (f : C(E, M)) : C(Y, M) :=
  let _ := finite_pull (p := p) s
  norm (pull_cover hp s)
    (f.comp ⟨Function.Pullback.snd, continuous_snd.comp continuous_subtype_val⟩)

/-- **The norm along a finite covering commutes with continuous base change.**

Let $p:E\to B$ be a covering map with finite fibres, $s:Y\to B$ continuous, and $f:E\to M$
continuous into an additive commutative monoid with continuous addition. In the pullback
$\{(y,e):s(y)=p(e)\}\to Y$, take the norm of $(y,e)\mapsto f(e)$ by summing over each fibre.
The resulting continuous map on $Y$ equals the norm of $f$ along $p$ composed with $s$. There
is no surjectivity condition on $s$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §3.G, p. 321, for the finite-cover transfer obtained by summing
lifts of a singular simplex. The statement here about sums of values of a continuous map is
derived. -/
lemma baseChange_eq [∀ b, Finite (p ⁻¹' {b})] (s : C(Y, B)) (f : C(E, M)) :
    baseChange hp s f = (norm hp f).comp s :=
  ContinuousMap.ext fun y ↦ (baseChange_value s hp f y).symm

end Functorial
lemma norm_add [∀ b, Finite (p ⁻¹' {b})] (f g : C(E, M)) :
    norm hp (f + g) = norm hp f + norm hp g := by
  classical
  ext b; let _ := Fintype.ofFinite (p ⁻¹' {b})
  change norm hp (f + g) b = norm hp f b + norm hp g b
  simp only [norm_value, finsum_eq_sum_of_fintype, ContinuousMap.add_apply,
    Finset.sum_add_distrib]

private def sumFiber {Y : Type*} {q : Y → B} (b : B) :
    (p ⁻¹' {b}) ⊕ (q ⁻¹' {b}) ≃ (Sum.elim p q) ⁻¹' {b} where
  toFun :=
    Sum.elim (fun e ↦ ⟨Sum.inl e.val, e.property⟩) (fun e ↦ ⟨Sum.inr e.val, e.property⟩)
  invFun
    z :=
    match z with
    | ⟨.inl e, h⟩ => .inl ⟨e, h⟩
    | ⟨.inr e, h⟩ => .inr ⟨e, h⟩
  left_inv z := by cases z <;> rfl
  right_inv z := by rcases z with ⟨e | e, h⟩ <;> rfl

lemma sum_value {Y : Type*} [TopologicalSpace Y] {q : Y → B} (hq : IsCoveringMap q)
    [∀ b, Finite (p ⁻¹' {b})] [∀ b, Finite (q ⁻¹' {b})] (f : C(E, M)) (g : C(Y, M))
    (b : B) :
    (∑ᶠ e : (Sum.elim p q) ⁻¹' {b}, Sum.elim f g e.val) = norm hp f b + norm hq g b := by
  classical
  let _ := Fintype.ofFinite (p ⁻¹' {b}); let _ := Fintype.ofFinite (q ⁻¹' {b})
  let e := sumFiber (p := p) (q := q) b
  let _ := Fintype.ofEquiv _ e
  simp only [norm_value, finsum_eq_sum_of_fintype]
  rw [← e.sum_comp (fun z ↦ Sum.elim f g z.val), Fintype.sum_sum_type]; rfl

/-! ## Calibrating on a connected power cover of the circle -/

local notation:max "powMap" m:arg => (m • · : UnitAddCircle → UnitAddCircle)
private lemma power_cover (m : ℕ) [NeZero m] : IsCoveringMap (powMap m) :=
  (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) m).isCoveringMap

private lemma div_sheet (m : ℕ) [NeZero m] (u : ℝ) : m • π (u / m) = π u := by
  rw [← map_nsmul, nsmul_eq_mul]; congr 1
  field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast NeZero.ne m]

private def powerLabels (m : ℕ) [NeZero m] (u : ℝ) : ZMod m ≃ (powMap m) ⁻¹' {π u} := by
  let v := π (u / m)
  have ker (j : ZMod m) : m • ZMod.toAddCircle j = 0 := by
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  let F (j : ZMod m) : (powMap m) ⁻¹' {π u} :=
    ⟨v + ZMod.toAddCircle j, by
      change m • (v + ZMod.toAddCircle j) = π u
      rw [nsmul_add, ker, add_zero]; exact div_sheet m u⟩
  apply Equiv.ofBijective F; constructor
  · intro j k e
    exact ZMod.toAddCircle_injective m (add_left_cancel (congrArg Subtype.val e))
  · intro z
    have e : m • (z.val - v) = 0 := by
      rw [nsmul_sub, show m • z.val = π u from z.property, div_sheet, sub_self]
    obtain ⟨j, _, hj⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos m)).mp e
    refine ⟨(j : ZMod m), Subtype.ext ?_⟩
    change v + ZMod.toAddCircle (j : ZMod m) = z.val; rw [ZMod.toAddCircle_natCast]
    simp only [mul_one] at hj; rw [hj]; abel

private lemma power_finite (m : ℕ) [NeZero m] (x : UnitAddCircle) :
    Finite (powMap m ⁻¹' {x}) := by
  obtain ⟨v, rfl⟩ := (QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ))) x
  exact Finite.of_equiv _ (powerLabels m v)

def powerNorm (m : ℕ) [NeZero m] (f : C(UnitAddCircle, UnitAddCircle)) :
    C(UnitAddCircle, UnitAddCircle) :=
  let _ := power_finite m
  norm (power_cover m) f

lemma power_samples (m : ℕ) [NeZero m] (f : C(UnitAddCircle, UnitAddCircle)) (u : ℝ) :
    powerNorm m f (u : UnitAddCircle) =
      ∑ j : Fin m, f (((u + (j.val : ℝ)) / m : ℝ) : UnitAddCircle) := by
  let _ := power_finite m; let _ := Fintype.ofFinite (powMap m ⁻¹' {π u})
  let H := (ZMod.finEquiv m).toEquiv.trans (powerLabels m u)
  change (∑ᶠ e : powMap m ⁻¹' {π u}, f e.val) = _
  rw [finsum_eq_sum_of_fintype, ← H.sum_comp (fun z ↦ f z.val)]
  apply Finset.sum_congr rfl; intro j _; congr 1
  change π (u / m) + ZMod.toAddCircle ((ZMod.finEquiv m) j) = π ((u + j.val) / m)
  rw [finResidue]
  rw [ZMod.toAddCircle_natCast, add_div, map_add]; rfl

local notation "positiveTurn" => AddCircle.zsmulLoop 1 0 1
private def realLift (f : C(UnitAddCircle, UnitAddCircle)) : C(ℝ, ℝ) :=
  (circleCover.existsUnique_continuousMap_lifts (f.comp ⟨π, circleCover.continuous⟩) 0
      (AddCircle.equivIco 1 0 (f (π 0))).val (AddCircle.coe_equivIco)).exists.choose

private lemma realLift_proj (f : C(UnitAddCircle, UnitAddCircle)) (u : ℝ) :
    π (realLift f u) = f (π u) :=
  congrFun
    (circleCover.existsUnique_continuousMap_lifts (f.comp ⟨π, circleCover.continuous⟩) 0
          (AddCircle.equivIco 1 0 (f (π 0))).val
          (AddCircle.coe_equivIco)).exists.choose_spec.2
    u

private lemma positive_val (t : unitInterval) : positiveTurn t = π t := by
  simp [AddCircle.zsmulLoop, π]

/-- **Taking the norm along a positive circle power preserves winding number.**

Let $T=\mathbb R/\mathbb Z$, let $m\ge1$, and let $f:T\to T$ be continuous. Define $N_m f(x)$
by summing $f$ over the $m$ points $u$ such that $mu=x$. On the positive generator
$t\mapsto[t]$, the winding of $N_m f$ equals the winding of $f$ itself. This is the norm of a
map upstairs, not precomposition of a map downstairs by the power cover.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.1, Theorem 1.7, pp. 29–30, for positive circle winding, and
§1.3, pp. 68–69, for endpoint permutations of circle covers. The norm and its concrete readout
are derived here. -/
theorem power_winding (m : ℕ) [NeZero m] (f : C(UnitAddCircle, UnitAddCircle)) :
    winding (powerNorm m f) positiveTurn = winding f positiveTurn := by
  let F := realLift f
  let L : C(unitInterval, ℝ) :=
    ⟨fun t ↦ ∑ j : Fin m, F (((t : ℝ) + j.val) / m),
      continuous_finsetSum _ fun j _ ↦
        F.continuous.comp ((continuous_subtype_val.add continuous_const).div_const _)⟩
  have h : π ∘ L = (powerNorm m f).comp (positiveTurn).toContinuousMap := by
    funext t
    change π (∑ j : Fin m, F (((t : ℝ) + j.val) / m)) = powerNorm m f (positiveTurn t)
    rw [positive_val, map_sum]; change _ = powerNorm m f ((t : ℝ) : UnitAddCircle)
    rw [power_samples]
    exact Finset.sum_congr rfl fun j _ ↦ realLift_proj ..
  let U : C(unitInterval, ℝ) := ⟨fun t ↦ F t, F.continuous.comp continuous_subtype_val⟩
  have hu : π ∘ U = f.comp (positiveTurn).toContinuousMap :=
    funext fun t ↦ (realLift_proj f _).trans (congrArg f (positive_val t).symm)
  apply Int.cast_injective (α := ℝ)
  rw [winding_rise, winding_rise, rise_calc _ L h, rise_calc _ U hu]
  let V (j : ℕ) := F (j / m)
  change
    (∑ j : Fin m, F (((1 : ℝ) + j.val) / m)) - (∑ j : Fin m, F (((0 : ℝ) + j.val) / m)) =
      F 1 - F 0
  simp only [zero_add, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ j : Fin m, (V (j.val + 1) - V j.val) := by
      apply Finset.sum_congr rfl; intro j _
      dsimp [V]; push_cast; rw [add_comm (j.val : ℝ) 1]
    _ = V m - V 0 := by
      exact
        (Fin.sum_univ_eq_sum_range (fun j ↦ V (j + 1) - V j) m).trans
          (Finset.sum_range_sub V m)
    _ = _ := by simp [V, show (m : ℝ) ≠ 0 by exact_mod_cast NeZero.ne m]

/-! ## A cover with two monodromy cycles -/

lemma winding_add {X : Type*} [TopologicalSpace X] (f g : C(X, UnitAddCircle)) {x : X}
    (c : Path x x) : winding (f + g) c = winding f c + winding g c := by
  let F := angle (f.comp c.toContinuousMap); let G := angle (g.comp c.toContinuousMap)
  have h : π ∘ (F + G) = (f + g).comp c.toContinuousMap := by
    funext t
    change π (F t + G t) = f (c t) + g (c t); rw [map_add]
    exact congrArg₂ (· + ·) (congrFun (angle_proj _) t) (congrFun (angle_proj _) t)
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_add, winding_rise, winding_rise, winding_rise, rise_calc _ (F + G) h]
  change F 1 + G 1 - (F 0 + G 0) = (F 1 - F 0) + (G 1 - G 0); ring

include hp in
private lemma sum_local {Y : Type*} [TopologicalSpace Y] {q : Y → B}
    (hq : IsCoveringMap q) : IsLocalHomeomorph (Sum.elim p q) := by
  let s := Sum.elim p q
  have h₁ : IsLocalHomeomorphOn (s ∘ Sum.inl) univ :=
    hp.isLocalHomeomorph.isLocalHomeomorphOn
  have h₂ : IsLocalHomeomorphOn (s ∘ Sum.inr) univ :=
    hq.isLocalHomeomorph.isLocalHomeomorphOn
  intro v; rcases v with x | y
  · exact
      (h₁.of_comp_right IsOpenEmbedding.inl.isLocalHomeomorph.isLocalHomeomorphOn) _
        ⟨x, trivial, rfl⟩
  · exact
      (h₂.of_comp_right IsOpenEmbedding.inr.isLocalHomeomorph.isLocalHomeomorphOn) _
        ⟨y, trivial, rfl⟩

abbrev splitPower (m n : ℕ) :=
  Sum.elim (powMap m) (powMap n)

lemma split_cover (m n : ℕ) [NeZero m] [NeZero n] : IsCoveringMap (splitPower m n) :=
  isLocalHomeomorph_iff_isCoveringMap.mp (sum_local (power_cover m) (power_cover n))

lemma split_finite (m n : ℕ) [NeZero m] [NeZero n] (x : UnitAddCircle) :
    Finite ((splitPower m n) ⁻¹' {x}) := by
  let _ := power_finite m x
  let _ := power_finite n x
  exact Finite.of_equiv _ (sumFiber (p := powMap m) (q := powMap n) x)

@[expose] def splitNorm (m n : ℕ) [NeZero m] [NeZero n] (f g : C(UnitAddCircle, UnitAddCircle)) :
    C(UnitAddCircle, UnitAddCircle) :=
  let _ := split_finite m n
  norm (split_cover m n) ⟨Sum.elim f g, continuous_sum_dom.mpr ⟨f.continuous, g.continuous⟩⟩

lemma splitNorm_eq (m n : ℕ) [NeZero m] [NeZero n] (f g : C(UnitAddCircle, UnitAddCircle)) :
    splitNorm m n f g = powerNorm m f + powerNorm n g := by
  let _ := power_finite m; let _ := power_finite n
  exact ContinuousMap.ext fun b ↦ sum_value (power_cover m) (power_cover n) f g b

lemma split_winding (m n : ℕ) [NeZero m] [NeZero n]
    (f g : C(UnitAddCircle, UnitAddCircle)) :
    winding (splitNorm m n f g) positiveTurn =
      winding f positiveTurn + winding g positiveTurn :=
  by rw [splitNorm_eq, winding_add, power_winding, power_winding]

private def move (m : ℕ) (x : UnitAddCircle) : C(unitInterval, UnitAddCircle) :=
  ⟨fun t ↦ x + π ((t : ℝ) / m),
    continuous_const.add (circleCover.continuous.comp (continuous_subtype_val.div_const _))⟩

private lemma move_proj (m : ℕ) [NeZero m] (x : UnitAddCircle) (hx : m • x = 0)
    (t : unitInterval) : m • move m x t = positiveTurn t := by
  change m • (x + π ((t : ℝ) / m)) = _
  rw [nsmul_add, hx, zero_add, div_sheet, positive_val]

private lemma move_start (m : ℕ) (x : UnitAddCircle) : move m x 0 = x := by
  change x + π (0 / m) = _; simp

local notation:max "splitPerm" m:arg n:arg => perm (split_cover m n) positiveTurn
private lemma split_left (m n : ℕ) [NeZero m] [NeZero n] (x : UnitAddCircle)
    (hx : m • x = 0) :
    (splitPerm m n (⟨Sum.inl x, hx⟩ : splitPower m n ⁻¹' {0})).val =
      Sum.inl (x + ((1 / (m : ℝ) : ℝ) : UnitAddCircle)) := by
  let L :=
    (⟨Sum.inl, continuous_inl⟩ : C(UnitAddCircle, UnitAddCircle ⊕ UnitAddCircle)).comp
      (move m x)
  exact
    (split_cover m n).monodromy_eq_apply_one (e := ⟨Sum.inl x, hx⟩) (γ := positiveTurn)
      (Γ := L) (funext fun t ↦ move_proj m x hx t) (congrArg Sum.inl (move_start m x))

private lemma split_right (m n : ℕ) [NeZero m] [NeZero n] (x : UnitAddCircle)
    (hx : n • x = 0) :
    (splitPerm m n (⟨Sum.inr x, hx⟩ : splitPower m n ⁻¹' {0})).val =
      Sum.inr (x + ((1 / (n : ℝ) : ℝ) : UnitAddCircle)) := by
  let L :=
    (⟨Sum.inr, continuous_inr⟩ : C(UnitAddCircle, UnitAddCircle ⊕ UnitAddCircle)).comp
      (move n x)
  exact
    (split_cover m n).monodromy_eq_apply_one (e := ⟨Sum.inr x, hx⟩) (γ := positiveTurn)
      (Γ := L) (funext fun t ↦ move_proj n x hx t) (congrArg Sum.inr (move_start n x))

private def zeroLabels (m : ℕ) [NeZero m] : ZMod m ≃ powMap m ⁻¹' {0} :=
  (powerLabels m 0).trans (Equiv.subtypeEquivRight (fun x ↦ by simp))

private lemma zeroLabels_at (m : ℕ) [NeZero m] (j : ZMod m) :
    (zeroLabels m j).val = ZMod.toAddCircle j := by
  change π (0 / m) + ZMod.toAddCircle j = _; simp

def splitRoots (m n : ℕ) [NeZero m] [NeZero n] :
    (ZMod m ⊕ ZMod n) ≃ splitPower m n ⁻¹' {0} :=
  (Equiv.sumCongr (zeroLabels m) (zeroLabels n)).trans (sumFiber 0)

lemma splitRoots_left (m n : ℕ) [NeZero m] [NeZero n] (j : ZMod m) :
    (splitRoots m n (.inl j)).val = .inl (ZMod.toAddCircle j) :=
  congrArg Sum.inl (zeroLabels_at m j)

lemma splitRoots_right (m n : ℕ) [NeZero m] [NeZero n] (j : ZMod n) :
    (splitRoots m n (.inr j)).val = .inr (ZMod.toAddCircle j) :=
  congrArg Sum.inr (zeroLabels_at n j)

/-- **Monodromy on two circle power covers advances each root index by one.**

For positive integers $m,n$, map the disjoint union of two copies of $T=\mathbb R/\mathbb Z$
to $T$ by multiplication by $m$ on the first and by $n$ on the second. Index the points over
zero in the two components by $j\bmod m$ and $k\bmod n$, representing the points $[j/m]$ and
$[k/n]$. Following the positive loop $t\mapsto[t]$ carries a point on the first component to
the index $j+1$ and on the second to the index $k+1$; it does not exchange components.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.1, Theorem 1.7, pp. 29–30, for positive circle winding, and
§1.3, pp. 68–69, for endpoint permutations of circle covers. The norm and its concrete readout
are derived here. -/
lemma split_step (m n : ℕ) [NeZero m] [NeZero n] (j : ZMod m ⊕ ZMod n) :
    splitPerm m n (splitRoots m n j) = splitRoots m n (j.map (· + 1) (· + 1)) := by
  cases j with
  | inl j =>
    apply Subtype.ext; rw [Sum.map_inl, splitRoots_left]
    change (splitPerm m n ⟨.inl (zeroLabels m j).val, _⟩).val = _
    refine (split_left m n _ (zeroLabels m j).property).trans ?_
    rw [zeroLabels_at, map_add]; congr 2
    simpa only [Int.cast_one, Int.cast_ofNat] using
      (ZMod.toAddCircle_intCast (N := m) (1 : ℤ)).symm
  | inr j =>
    apply Subtype.ext; rw [Sum.map_inr, splitRoots_right]
    change (splitPerm m n ⟨.inr (zeroLabels n j).val, _⟩).val = _
    refine (split_right m n _ (zeroLabels n j).property).trans ?_
    rw [zeroLabels_at, map_add]; congr 2
    simpa only [Int.cast_one, Int.cast_ofNat] using
      (ZMod.toAddCircle_intCast (N := n) (1 : ℤ)).symm

/-! ## Arguments and winding tests for circle maps -/

private def windHom (f : C(UnitAddCircle, UnitAddCircle)) :
    FundamentalGroup UnitAddCircle 0 →* Multiplicative ℤ :=
  (AddCircle.windingNumberIso (f 0)).toMonoidHom.comp (FundamentalGroup.map f 0)

private lemma pow_generator (g : FundamentalGroup UnitAddCircle 0) :
    ∃ k : ℤ, g = (.of (.mk positiveTurn) : FundamentalGroup UnitAddCircle 0) ^ k := by
  let e := AddCircle.windingNumberIso (0 : UnitAddCircle)
  let z : FundamentalGroup UnitAddCircle 0 := .of (.mk positiveTurn)
  have h : e z = Multiplicative.ofAdd (1 : ℤ) :=
    Multiplicative.toAdd.injective (AddCircle.windingNumber_zsmulLoop 0 1)
  refine ⟨(e g).toAdd, e.injective ?_⟩; change _ = e (z ^ _); rw [map_zpow, h]
  apply Multiplicative.toAdd.injective; change (e g).toAdd = (e g).toAdd • (1 : ℤ); simp

private lemma circle_lift_iff (f : C(UnitAddCircle, UnitAddCircle)) :
    (∃ F : C(UnitAddCircle, ℝ), ∀ x, (F x : UnitAddCircle) = f x) ↔
      winding f positiveTurn = 0 := by
  let _ : LocallyPathConnectedSpace UnitAddCircle :=
    (QuotientAddGroup.isQuotientMap_mk
        (AddSubgroup.zmultiples (1 : ℝ))).locallyPathConnectedSpace
  apply (norm_lift_iff f 0).trans; constructor
  · exact fun H ↦ H positiveTurn
  · intro h c; let z : FundamentalGroup UnitAddCircle 0 := .of (.mk positiveTurn)
    have hz : windHom f z = 1 := Multiplicative.toAdd.injective h
    obtain ⟨k, hk⟩ := pow_generator (.of (.mk c))
    change (windHom f (.of (.mk c))).toAdd = 0
    rw [hk]; change (windHom f (z ^ k)).toAdd = 0; rw [map_zpow, hz, one_zpow]; rfl

/-- **The norm on two circle power covers has a real lift exactly when degrees cancel.**

Let $m,n\ge1$ and map two disjoint unit circles to $T=\mathbb R/\mathbb Z$ by multiplication
by $m$ and $n$, respectively. Put continuous maps $f,g:T\to T$ on the respective components
and sum their values over the full fibre of this covering. The resulting map on $T$ lifts
continuously to $\mathbb R$ if and only if $\deg f+\deg g=0$, with degrees taken on the
positive loop. The two sheet numbers do not weight the degrees.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.1, Theorem 1.7, pp. 29–30, for positive circle winding, and
§1.3, pp. 68–69, for endpoint permutations of circle covers. The norm and its concrete readout
are derived here. -/
lemma split_lift_iff (m n : ℕ) [NeZero m] [NeZero n]
    (f g : C(UnitAddCircle, UnitAddCircle)) :
    (∃ F : C(UnitAddCircle, ℝ), ∀ x, (F x : UnitAddCircle) = splitNorm m n f g x) ↔
      winding f positiveTurn + winding g positiveTurn = 0 :=
  by rw [circle_lift_iff, split_winding]

omit [TopologicalSpace B] [ContinuousAdd M] in
private lemma chartHomotopy {f g : C(E, M)} (H : f.Homotopy g) (t : unitInterval) (b : B)
    [∀ x, Finite (p ⁻¹' {x})] :
    ∑ᶠ z : Prod.map (id : unitInterval → unitInterval) p ⁻¹' {(t, b)}, H z.val =
      ∑ᶠ e : p ⁻¹' {b}, H (t, e.val) := by
  classical
  let e : (p ⁻¹' {b}) ≃ Prod.map (id : unitInterval → unitInterval) p ⁻¹' {(t, b)} :=
    { toFun i := ⟨(t, i.val), Prod.ext rfl i.property⟩
      invFun z := ⟨z.val.2, congrArg Prod.snd z.property⟩
      left_inv _ := rfl
      right_inv z := Subtype.ext (Prod.ext (congrArg Prod.fst z.property).symm rfl) }
  let _ := Fintype.ofFinite (p ⁻¹' {b}); let _ := Fintype.ofEquiv _ e
  rw [finsum_eq_sum_of_fintype, ← e.sum_comp (fun z ↦ H z.val), finsum_eq_sum_of_fintype]
  rfl

omit [TopologicalSpace E] [TopologicalSpace B] in
private lemma prod_finite [∀ b, Finite (p ⁻¹' {b})] (z : unitInterval × B) :
    Finite (Prod.map (id : unitInterval → unitInterval) p ⁻¹' {z}) := by
  let f (v : Prod.map (id : unitInterval → unitInterval) p ⁻¹' {z}) : p ⁻¹' { z.2 } :=
    ⟨v.val.2, congrArg Prod.snd v.property⟩
  apply Finite.of_injective f; intro i j e; apply Subtype.ext
  apply Prod.ext _ (congrArg Subtype.val e)
  exact (congrArg Prod.fst i.property).trans (congrArg Prod.fst j.property).symm

def normHomotopy [∀ b, Finite (p ⁻¹' {b})] {f g : C(E, M)} (H : f.Homotopy g) :
    (norm hp f).Homotopy (norm hp g) := by
  let _ := prod_finite (p := p)
  let h : IsCoveringMap (Prod.map (id : unitInterval → unitInterval) p) :=
    (Homeomorph.refl _).isCoveringMap.prodMap hp
  refine
    { toContinuousMap := norm h H.toContinuousMap, map_zero_left := ?_, map_one_left := ?_ }
  · intro x; exact (chartHomotopy (p := p) H 0 x).trans (by simp [norm_value])
  · intro x; exact (chartHomotopy (p := p) H 1 x).trans (by simp [norm_value])

end CoverNorm
