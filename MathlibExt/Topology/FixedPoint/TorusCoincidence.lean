/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import MathlibExt.Topology.Covering.Lemmas
public import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic

/-! # Nielsen coincidence classes on finite-dimensional tori

The integer displacement of two lifted maps at a coincidence depends on the input lift by an
integer matrix. Its residue class tests a relative path homotopy. Brouwer's theorem, not just a
Lefschetz nonvanishing test, gives a point with every prescribed residue when the matrix has
nonzero determinant. The sharp count can be attained by changing only the second map.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
  online edition, §1.3, Proposition 1.30, p. 60 and Proposition 1.33, pp. 61–62 (covering lifts);
  §2.1, Corollary 2.15, p. 114 (Brouwer's theorem for a disk). These are background; the torus
  coincidence and minimum formulas are derived here.
-/

public section

noncomputable section

open Function Set Topology Matrix
open scoped unitInterval Matrix

namespace TorusCoincidence

local notation:max "T" n:arg => UnitAddTorus (Fin n)
local notation:max "R" n:arg => (Fin n → ℝ)
local notation:max "Z" n:arg => (Fin n → ℤ)
local notation:max "Mat" n:arg => Matrix (Fin n) (Fin n) ℤ

variable {n : ℕ}

def reduce (n : ℕ) : C(R n, T n) :=
  ⟨fun v i ↦ ↑(v i),
    continuous_pi fun i ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)⟩

lemma reduce_apply (u : R n) (i : Fin n) : reduce n u i = (u i : UnitAddCircle) := by rfl

private abbrev inc (z : Z n) : R n := fun i ↦ (z i : ℝ)

private lemma inc_inj : Injective (inc (n := n)) := fun _ _ h ↦
  funext fun i ↦ Int.cast_injective (congrFun h i)

private lemma inc_add (v w : Z n) : inc (v + w) = inc v + inc w :=
  funext fun _ ↦ Int.cast_add ..

private lemma inc_sub (v w : Z n) : inc (v - w) = inc v - inc w :=
  funext fun _ ↦ Int.cast_sub ..

private lemma red_zero (n : ℕ) : reduce n 0 = 0 := by rfl

private lemma red_add (v w : R n) : reduce n (v + w) = reduce n v + reduce n w :=
  funext fun _ ↦ AddCircle.coe_add ..

private lemma red_sub (v w : R n) : reduce n (v - w) = reduce n v - reduce n w :=
  funext fun _ ↦ AddCircle.coe_sub ..

private lemma red_int (z : Z n) : reduce n (inc z) = 0 := by
  funext i
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨z i, by simp⟩

private lemma shift_red (v : R n) (z : Z n) : reduce n (v + inc z) = reduce n v := by
  rw [red_add, red_int, add_zero]

private lemma ex_int (v : R n) (h : reduce n v = 0) : ∃ z : Z n, inc z = v := by
  have hex (i : Fin n) : ∃ k : ℤ, (k : ℝ) = v i := by
    obtain ⟨k, e⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (congrFun h i)
    exact ⟨k, by simpa using e⟩
  choose z hz using hex; exact ⟨z, funext hz⟩

private lemma red_eq (u v : R n) : reduce n u = reduce n v ↔ ∃ z : Z n, u = v + inc z := by
  constructor
  · intro h; obtain ⟨z, e⟩ := ex_int (u - v) (by rw [red_sub, h, sub_self])
    exact ⟨z, by rw [e]; abel⟩
  · rintro ⟨z, rfl⟩; exact shift_red ..

private lemma red_cover (n : ℕ) : IsCoveringMap (reduce n) :=
  IsCoveringMap.piMap (fun _ : Fin n ↦ AddCircle.isCoveringMap_coe (1 : ℝ))

private lemma red_oq (n : ℕ) : IsOpenQuotientMap (reduce n) :=
  IsOpenQuotientMap.piMap
    (fun _ : Fin n ↦
      QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ)))

private def repr (x : T n) : R n :=
  ((red_oq n).surjective x).choose

private lemma repr_proj (x : T n) : reduce n (repr x) = x :=
  ((red_oq n).surjective x).choose_spec

abbrev Lift (f : C(T n, T n)) :=
  { F : C(R n, R n) // ∀ x, reduce n (F x) = f (reduce n x) }

def chosenLift (f : C(T n, T n)) : Lift f := by
  have H :=
    (red_cover n).existsUnique_continuousMap_lifts (f.comp (reduce n)) 0
      (repr (f (reduce n 0))) (repr_proj _)
  exact ⟨H.exists.choose, congrFun H.exists.choose_spec.2⟩

private lemma constantShift {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] (x : X)
    (u v : C(X, R n)) (h : ∀ t, reduce n (u t) = reduce n (v t)) :
    ∃ z : Z n, ∀ t, u t = v t + inc z := by
  obtain ⟨z, hz⟩ := (red_eq ..).mp (h x); refine ⟨z, ?_⟩
  exact
    congrFun
      ((red_cover n).eq_of_comp_eq u.continuous (v.continuous.add continuous_const)
        (funext fun t ↦ (h t).trans (shift_red (v t) z).symm) x hz)

private lemma period_exists {f : C(T n, T n)} (F : Lift f) (z : Z n) :
    ∃ k : Z n, ∀ x, F.val (x + inc z) = F.val x + inc k :=
  constantShift 0
    ⟨fun x ↦ F.val (x + inc z), F.val.continuous.comp (continuous_id.add continuous_const)⟩
    F.val
    (fun x ↦ by
      change reduce n (F.val (x + inc z)) = _
      rw [F.property, shift_red, F.property])

private def step {f : C(T n, T n)} (F : Lift f) (z : Z n) :=
  (period_exists F z).choose

private lemma step_spec {f : C(T n, T n)} (F : Lift f) (z : Z n) (x : R n) :
    F.val (x + inc z) = F.val x + inc (step F z) :=
  (period_exists F z).choose_spec x

private def period {f : C(T n, T n)} (F : Lift f) : Z n →+ Z n where
  toFun := step F
  map_zero' := by
    apply inc_inj (n := n); have e := step_spec F 0 (0 : R n)
    have hz : inc (0 : Z n) = 0 := funext fun _ ↦ Int.cast_zero
    rw [hz, add_zero] at e; rw [hz]; exact add_left_cancel (e.symm.trans (add_zero _).symm)
  map_add' a b := by
    apply inc_inj (n := n); have h := step_spec F (a + b) (0 : R n)
    rw [inc_add, ← add_assoc, step_spec F b, step_spec F a, add_assoc] at h
    exact (add_left_cancel h).symm.trans (inc_add ..).symm

private def liftMatrix {f : C(T n, T n)} (F : Lift f) : Mat n :=
  Matrix.toLin'.symm (period F).toIntLinearMap

private lemma lift_rule {f : C(T n, T n)} (F : Lift f) (x : R n) (z : Z n) :
    F.val (x + inc z) = F.val x + inc ((liftMatrix F).mulVec z) := by
  have e : (liftMatrix F).mulVec z = period F z :=
    DFunLike.congr_fun (Matrix.toLin'.apply_symm_apply _) z
  rw [e]; exact (period_exists F z).choose_spec x

def windingMatrix (f : C(T n, T n)) : Mat n :=
  liftMatrix (chosenLift f)

private lemma matrix_ext {A B : Mat n} (h : ∀ z, A.mulVec z = B.mulVec z) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun z ↦ h z)

lemma lift_shift {f : C(T n, T n)} (F : Lift f) (x : R n) (z : Z n) :
    F.val (x + (fun j ↦ (z j : ℝ))) =
      F.val x + (fun i ↦ (((windingMatrix f).mulVec z) i : ℝ)) := by
  let G := chosenLift f
  obtain ⟨k, h⟩ :=
    constantShift 0 F.val G.val (fun x ↦ (F.property x).trans (G.property x).symm)
  rw [h, h, lift_rule G]; change _ = G.val x + inc k + inc ((liftMatrix G).mulVec z); abel

def axis (i : Fin n) : Path (0 : T n) 0 where
  toFun t := reduce n ((t : ℝ) • inc (Pi.single i (1 : ℤ)))
  continuous_toFun :=
    (reduce n).continuous.comp (continuous_subtype_val.smul continuous_const)
  source' := by simp [red_zero]
  target' := by simp [red_int]

lemma matrix_winding (f : C(T n, T n)) (i j : Fin n) :
    windingMatrix f i j =
      AddCircle.windingNumber
        (.of (.mk (((axis j).map f.continuous).map (continuous_apply i)))) := by
  let F := chosenLift f
  let l : C(unitInterval, ℝ) :=
    ⟨fun t ↦ F.val ((t : ℝ) • inc (Pi.single j (1 : ℤ))) i,
      (continuous_apply i).comp
        (F.val.continuous.comp (continuous_subtype_val.smul continuous_const))⟩
  have eq :
    ((↑) : ℝ → UnitAddCircle) ∘ l = ((axis j).map f.continuous).map (continuous_apply i) :=
    funext fun t ↦ congrFun (F.property _) i
  apply Int.cast_injective (α := ℝ); rw [AddCircle.windingNumber_eq_div _ l eq]
  have e := congrFun (lift_shift F 0 (Pi.single j (1 : ℤ))) i
  simp [l, Matrix.col] at e ⊢; linarith

/-! ## Displacement labels and path homotopy -/

variable {f g : C(T n, T n)}
abbrev Coin (f g : C(T n, T n)) :=
  { x : T n // f x = g x }

def Nielsen (f g : C(T n, T n)) (x y : Coin f g) : Prop :=
  ∃ c : Path x.val y.val,
    (c.map f.continuous).Homotopic ((c.map g.continuous).cast x.property y.property)

@[expose] def difference (f g : C(T n, T n)) :=
  windingMatrix f - windingMatrix g

local notation:max "Residues" F:arg G:arg => _ ⧸ LinearMap.range (Matrix.toLin' (difference F G))

local notation:max "displacement" F:arg G:arg => (Subtype.val F - Subtype.val G)

private lemma dshift (F : Lift f) (G : Lift g) (u : R n) (k : Z n) :
    displacement F G (u + inc k) = displacement F G u + inc ((difference f g).mulVec k) := by
  change
    F.val (u + inc k) - G.val (u + inc k) =
      (F.val u - G.val u) + inc ((windingMatrix f - windingMatrix g).mulVec k)
  rw [lift_shift, lift_shift, Matrix.sub_mulVec, inc_sub]; abel

private lemma exists_offset (F : Lift f) (G : Lift g) (u : R n)
    (hx : f (reduce n u) = g (reduce n u)) : ∃ a : Z n, inc a = displacement F G u :=
  ex_int _
    (by
      change reduce n (F.val u - G.val u) = _
      rw [red_sub, F.property, G.property, hx, sub_self])

private def offset (F : Lift f) (G : Lift g) (x : Coin f g) : Z n :=
  (exists_offset F G (repr x.val) (by rw [repr_proj]; exact x.property)).choose

private lemma offset_spec (F : Lift f) (G : Lift g) (x : Coin f g) :
    inc (offset F G x) = displacement F G (repr x.val) :=
  (exists_offset F G (repr x.val) (by rw [repr_proj]; exact x.property)).choose_spec

def label (F : Lift f) (G : Lift g) (x : Coin f g) : Residues f g :=
  Submodule.Quotient.mk (offset F G x)

lemma label_at (F : Lift f) (G : Lift g) (x : Coin f g) (u : R n) (z : Z n)
    (hu : reduce n u = x.val) (hz : F.val u - G.val u = (fun i ↦ (z i : ℝ))) :
    label F G x = Submodule.Quotient.mk z := by
  obtain ⟨k, e⟩ := (red_eq u (repr x.val)).mp (hu.trans (repr_proj _).symm)
  change displacement F G u = inc z at hz
  rw [e, dshift, ← offset_spec, ← inc_add] at hz
  have eq := inc_inj hz
  apply Eq.symm; apply (Submodule.Quotient.eq _).mpr
  refine ⟨k, ?_⟩; change (difference f g).mulVec k = z - offset F G x; rw [← eq]; abel

private lemma shifted (F F' : Lift f) : ∃ a : Z n, ∀ u, F'.val u = F.val u + inc a :=
  constantShift 0 F'.val F.val fun x ↦ (F'.property x).trans (F.property x).symm

/-- **Changing the lifts translates all torus coincidence labels by one common residue.**

Let $T^n=(\mathbb R/\mathbb Z)^n$ and let $f,g:T^n\to T^n$ be continuous. Write $D=A_f-A_g$
for the difference of their integer winding matrices. For lifts $F,G$ to $\mathbb R^n$, the
label at a coincidence $[u]$ is the class of $F(u)-G(u)$ modulo $D\mathbb Z^n$. Replacing
$F,G$ by any other pair of lifts adds constant integer vectors $a,b$ to the two lifts and
translates every coincidence label by the class of $a-b$. Equality of two labels does not
depend on either lift.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.3, Proposition 1.30, p. 60 and Proposition 1.33, pp. 61–62, on
covering homotopies and lifting, as background. The common translation of the coincidence
labels is derived here. -/
lemma change_lifts (F F' : Lift f) (G G' : Lift g) :
    ∃ a b : Z n,
      (∀ u, F'.val u = F.val u + (fun i ↦ (a i : ℝ))) ∧
        (∀ u, G'.val u = G.val u + (fun i ↦ (b i : ℝ))) ∧
          ∀ x, label F' G' x = label F G x + Submodule.Quotient.mk (a - b) := by
  obtain ⟨a, ha⟩ := shifted F F'; obtain ⟨b, hb⟩ := shifted G G'
  refine ⟨a, b, ha, hb, fun x ↦ ?_⟩
  change label F' G' x = Submodule.Quotient.mk (offset F G x + (a - b))
  apply label_at F' G' x _ _ (repr_proj _)
  change displacement F' G' (repr x.val) = inc (offset F G x + (a - b))
  rw [inc_add, offset_spec, inc_sub]; change F'.val _ - G'.val _ = (F.val _ - G.val _) + _
  rw [ha, hb]; abel

private lemma same_endpoint {x y : T n} (a b : Path x y) (u v : C(unitInterval, R n))
    (hu : reduce n ∘ u = a) (hv : reduce n ∘ v = b) (hs : u 0 = v 0) :
    a.Homotopic b ↔ u 1 = v 1 := by
  let h := red_cover n; let e : reduce n ⁻¹' { x } := ⟨u 0, (congrFun hu 0).trans a.source⟩
  constructor
  · intro hp; have h₁ := h.monodromy_eq_apply_one (e := e) (Γ := u) hu rfl
    have h₂ := h.monodromy_eq_apply_one (e := e) (Γ := v) hv hs.symm
    exact
      h₁.symm.trans
        ((congrArg (fun c : Path.Homotopic.Quotient x y ↦ (h.monodromy c e).val)
              (Path.Homotopic.Quotient.eq.mpr hp)).trans
          h₂)
  · intro ht; let p : Path (u 0) (u 1) := ⟨u, rfl, rfl⟩
    let q : Path (u 0) (u 1) := ⟨v, hs.symm, ht.symm⟩
    have hh := (SimplyConnectedSpace.paths_homotopic p q).map (reduce n)
    have h₀ := ((congrFun hu 0).trans a.source).symm
    have h₁ := ((congrFun hu 1).trans a.target).symm
    have ep : (p.map (reduce n).continuous).cast h₀ h₁ = a := Path.ext hu
    have eq : (q.map (reduce n).continuous).cast h₀ h₁ = b := Path.ext hv
    rw [← ep, ← eq]; exact hh.pathCast h₀ h₁

private lemma path_test (F : Lift f) (G : Lift g) (x y : Coin f g) (c : Path x.val y.val)
    (u : C(unitInterval, R n)) (hu : reduce n ∘ u = c) (k : Z n)
    (hk : displacement F G (u 0) = inc k) :
    (c.map f.continuous).Homotopic ((c.map g.continuous).cast x.property y.property) ↔
      displacement F G (u 1) = inc k := by
  let l := F.val.comp u; let r := G.val.comp u + ContinuousMap.const _ (inc k)
  have hl : reduce n ∘ l = c.map f.continuous :=
    funext fun t ↦ (F.property _).trans (congrArg f (congrFun hu t))
  have hr : reduce n ∘ r = (c.map g.continuous).cast x.property y.property :=
    funext fun t ↦ (shift_red _ k).trans ((G.property _).trans (congrArg g (congrFun hu t)))
  rw [same_endpoint _ _ l r hl hr
      (show F.val (u 0) = G.val (u 0) + inc k by
        change F.val (u 0) - G.val (u 0) = inc k at hk; rw [← hk]; abel)]
  change F.val (u 1) = G.val (u 1) + inc k ↔ F.val (u 1) - G.val (u 1) = inc k
  constructor <;> intro h <;> linear_combination h

/-- **Torus coincidence points are Nielsen equivalent exactly when their labels agree.**

For continuous self-maps $f,g$ of the finite-dimensional torus $T^n=(\mathbb R/\mathbb Z)^n$,
fix lifts $F,G:\mathbb R^n\to\mathbb R^n$, and write $D=A_f-A_g$ for their winding-matrix
difference. Two coincidence points are joined by a path whose images under $f$ and $g$ are
homotopic relative to both endpoints if and only if their integer lift displacements agree
modulo $D\mathbb Z^n$. The joining path need not remain in the coincidence set. This
equivalence holds even when $D$ is singular.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.3, Proposition 1.30, p. 60 and Proposition 1.33, pp. 61–62, on
covering homotopies and lifting, as background. The coincidence-label equivalence is derived
here. -/
theorem nielsen_iff (F : Lift f) (G : Lift g) (x y : Coin f g) :
    Nielsen f g x y ↔ label F G x = label F G y := by
  let u := repr x.val; let v := repr y.val; let k := offset F G x
  have hu : reduce n u = x.val := repr_proj _; have hv : reduce n v = y.val := repr_proj _
  have hk : displacement F G u = inc k := (offset_spec ..).symm
  constructor
  · rintro ⟨c, hom⟩; let h := red_cover n
    let l := h.liftPath c.toContinuousMap u (c.source.trans hu.symm)
    have hl : reduce n ∘ l = c := h.liftPath_lifts ..
    have h₀ : l 0 = u := h.liftPath_zero c.toContinuousMap u _
    have e := (path_test F G x y c l hl k (h₀ ▸ hk)).mp hom
    exact (label_at F G y _ k ((congrFun hl 1).trans c.target) e).symm
  · intro h; obtain ⟨z, hz⟩ := (Submodule.Quotient.eq _).mp h
    change (difference f g).mulVec z = offset F G x - offset F G y at hz
    let l := PathConnectedSpace.somePath u (v + inc z)
    let c := (l.map (reduce n).continuous).cast hu.symm ((shift_red v z).trans hv).symm
    refine ⟨c, (path_test F G x y c l.toContinuousMap rfl k ?_).mpr ?_⟩
    · rw [show l.toContinuousMap 0 = u from l.source]; exact hk
    · rw [show l.toContinuousMap 1 = v + inc z from l.target, dshift, hz, inc_sub, ←
        offset_spec]
      change _ = inc (offset F G x); abel

/-! ## Solving a lifted displacement equation -/

private def realMatrix (A : Mat n) :=
  (Int.castRingHom ℝ).mapMatrix A

private def lin (A : Mat n) : R n →L[ℝ] R n :=
  LinearMap.toContinuousLinearMap (realMatrix A).toLin'

private lemma lin_eq (A : Mat n) (u : R n) : lin A u = (realMatrix A).mulVec u := by rfl

private lemma lin_int (A : Mat n) (z : Z n) : lin A (inc z) = inc (A.mulVec z) := by
  funext i
  change (∑ j, (A i j : ℝ) * (z j : ℝ)) = ((∑ j, A i j * z j : ℤ) : ℝ); push_cast; rfl

private lemma det_real (A : Mat n) : (realMatrix A).det = (A.det : ℝ) :=
  ((Int.castRingHom ℝ).map_det A).symm

private def realEquiv (A : Mat n) (h : A.det ≠ 0) :=
  (lin A).toContinuousLinearEquivOfDetNeZero
    (by
      change LinearMap.det (realMatrix A).toLin' ≠ 0; rw [LinearMap.det_toLin', det_real]
      exact_mod_cast h)

private lemma realEquiv_apply (A : Mat n) (h : A.det ≠ 0) (u : R n) :
    realEquiv A h u = lin A u := by exact (lin A).toContinuousLinearEquivOfDetNeZero_apply ..

private def residual (F : Lift f) (G : Lift g) : C(R n, R n) :=
  displacement F G - ⟨lin (difference f g), (lin (difference f g)).continuous⟩

private lemma res_factors (F : Lift f) (G : Lift g) :
    FactorsThrough (residual F G) (reduce n) := by
  intro u v h; obtain ⟨z, rfl⟩ := (red_eq u v).mp h
  change displacement F G (v + inc z) - lin _ (v + inc z) = displacement F G v - lin _ v
  rw [dshift, map_add, lin_int]; abel

private def phase (F : Lift f) (G : Lift g) : C(T n, R n) :=
  (red_oq n).isQuotientMap.lift (residual F G) (res_factors F G)

private lemma phase_red (F : Lift f) (G : Lift g) (u : R n) :
    phase F G (reduce n u) = residual F G u :=
  DFunLike.congr_fun ((red_oq n).isQuotientMap.lift_comp (residual F G) (res_factors F G)) u

private lemma split (F : Lift f) (G : Lift g) (u : R n) :
    displacement F G u = lin (difference f g) u + phase F G (reduce n u) := by
  rw [phase_red]
  change
    displacement F G u =
      lin (difference f g) u + (displacement F G u - lin (difference f g) u)
  abel

-- For a prescribed target b, the inverse real linear map sends b minus the periodic phase
-- into a bounded set. Brouwer supplies a fixed point of this map on a large closed ball.
private lemma onto_displacement (F : Lift f) (G : Lift g) (hd : (difference f g).det ≠ 0) :
    Surjective (displacement F G) := by
  intro b; let e := realEquiv (difference f g) hd
  let h : C(T n, R n) :=
    ⟨fun x ↦ e.symm (b - phase F G x),
      e.symm.continuous.comp (continuous_const.sub (phase F G).continuous)⟩
  obtain ⟨r, hr⟩ := (isCompact_range h.continuous).isBounded.subset_closedBall (0 : R n)
  have hz : 0 ≤ r := le_trans dist_nonneg (hr (mem_range_self (0 : T n)))
  obtain ⟨x, _, hx⟩ :=
    MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint (isCompact_closedBall 0 r)
      (convex_closedBall 0 r) ⟨0, Metric.mem_closedBall_self hz⟩
      (h.continuous.comp (reduce n).continuous).continuousOn
      (fun x _ ↦ hr (mem_range_self (reduce n x)))
  have eq := congrArg e hx; change e (e.symm (b - phase F G (reduce n x))) = e x at eq
  rw [e.apply_symm_apply] at eq; refine ⟨x, ?_⟩; rw [split, ← realEquiv_apply _ hd, ← eq]
  abel

/-- **Every cokernel residue occurs for torus maps with nonsingular winding difference.**

Let $f,g$ be continuous self-maps of $T^n=(\mathbb R/\mathbb Z)^n$ and fix lifts $F,G$ of
their compositions with $\mathbb R^n\to T^n$. If $D=A_f-A_g$ has nonzero determinant, then for
every class in $\mathbb Z^n/D\mathbb Z^n$ there is a point at which the original maps agree
and whose displacement $F(u)-G(u)$ represents the specified class. Neither map needs to be
affine, and its coincidences need not be isolated.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §2.1, Corollary 2.15, p. 114 (Brouwer’s disk theorem), and §1.3,
Proposition 1.33, pp. 61–62 (covering lifts), as background. The realization of prescribed
coincidence residues is derived here. -/
lemma label_surjective (F : Lift f) (G : Lift g) (hd : (difference f g).det ≠ 0) :
    Surjective (label F G) := by
  intro a; obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨u, hu⟩ := onto_displacement F G hd (inc z)
  have h : f (reduce n u) = g (reduce n u) := by
    rw [← F.property, ← G.property]; apply (red_eq ..).mpr; refine ⟨z, ?_⟩
    change F.val u - G.val u = inc z at hu; linear_combination hu
  exact ⟨⟨reduce n u, h⟩, label_at F G _ u _ rfl hu⟩

/-! ## Homotopy invariance of the winding matrix -/

lemma matrix_homotopy {f f' : C(T n, T n)} (H : f.Homotopic f') :
    windingMatrix f = windingMatrix f' := by
  obtain ⟨h⟩ := H; let F := chosenLift f
  let K : C(unitInterval × R n, T n) :=
    h.toContinuousMap.comp (ContinuousMap.fst.prodMk ((reduce n).comp ContinuousMap.snd))
  have h₀ (u : R n) : K (0, u) = reduce n (F.val u) :=
    (h.apply_zero _).trans (F.property _).symm
  let L := (red_cover n).liftHomotopy K F.val h₀
  have L₀ (u : R n) : L (0, u) = F.val u := (red_cover n).liftHomotopy_zero K F.val h₀ u
  have proj (p : unitInterval × R n) : reduce n (L p) = K p :=
    congrFun ((red_cover n).liftHomotopy_lifts K F.val h₀) p
  let G : Lift f' :=
    ⟨⟨fun u ↦ L (1, u), L.continuous.comp (continuous_const.prodMk continuous_id)⟩, fun u ↦
      (proj (1, u)).trans (h.apply_one _)⟩
  apply matrix_ext; intro z; let k := (windingMatrix f).mulVec z
  let a : C(unitInterval × R n, R n) :=
    L.comp (ContinuousMap.fst.prodMk (ContinuousMap.snd + ContinuousMap.const _ (inc z)))
  let b := L + ContinuousMap.const _ (inc k)
  have eq : reduce n ∘ a = reduce n ∘ b := by
    funext p; change reduce n (L (p.1, p.2 + inc z)) = reduce n (L p + inc k)
    rw [shift_red, proj, proj]
    change h (p.1, reduce n (p.2 + inc z)) = h (p.1, reduce n p.2); rw [shift_red]
  have e :=
    (red_cover n).eq_of_comp_eq a.continuous b.continuous eq ((0 : unitInterval), (0 : R n))
      (by change L (0, 0 + inc z) = L (0, 0) + inc k; rw [L₀, L₀, lift_shift])
  have at1 := congrFun e ((1 : unitInterval), (0 : R n))
  change G.val (0 + inc z) = G.val 0 + inc k at at1; rw [lift_shift] at at1
  exact inc_inj (add_left_cancel at1).symm

/-! ## Affine torus models -/

private def realModel (A : Mat n) : C(R n, T n) :=
  (reduce n).comp ⟨lin A, (lin A).continuous⟩

private lemma model_factors (A : Mat n) : FactorsThrough (realModel A) (reduce n) := by
  intro x y h; obtain ⟨z, rfl⟩ := (red_eq x y).mp h
  change reduce n (lin A (y + inc z)) = reduce n (lin A y)
  rw [map_add, lin_int, shift_red]

def model (A : Mat n) : C(T n, T n) :=
  (red_oq n).isQuotientMap.lift (realModel A) (model_factors A)

private lemma model_red (A : Mat n) (u : R n) : model A (reduce n u) = reduce n (lin A u) :=
  DFunLike.congr_fun ((red_oq n).isQuotientMap.lift_comp (realModel A) (model_factors A)) u

lemma model_value (A : Mat n) (u : R n) (i : Fin n) :
    model A (reduce n u) i = (((∑ j, (A i j : ℝ) * u j) : ℝ) : UnitAddCircle) := by
  rw [model_red]; rfl

def modelLift (A : Mat n) : Lift (model A) :=
  ⟨⟨lin A, (lin A).continuous⟩, fun u ↦ (model_red A u).symm⟩

lemma modelLift_apply (A : Mat n) (u : R n) (i : Fin n) :
    (modelLift A).val u i = ∑ j, (A i j : ℝ) * u j := by rfl

lemma matrix_model (A : Mat n) : windingMatrix (model A) = A := by
  let F := modelLift A
  apply matrix_ext; intro z; have e := lift_shift F 0 z
  change lin A (0 + inc z) = lin A 0 + inc ((windingMatrix (model A)).mulVec z) at e
  rw [zero_add, map_zero, zero_add, lin_int] at e; exact inc_inj e.symm

private lemma downstairs_split (F : Lift f) (G : Lift g) (x : T n) :
    f x - g x = model (difference f g) x + reduce n (phase F G x) := by
  obtain ⟨u, rfl⟩ := (red_oq n).surjective x
  rw [model_red, ← red_add, ← split, ← F.property, ← G.property, ← red_sub]; rfl

def target (f : C(T n, T n)) (A : Mat n) (b : R n) : C(T n, T n) :=
  f - (model A + ContinuousMap.const _ (reduce n b))

lemma target_homotopic (f g : C(T n, T n)) (b : R n) :
    g.Homotopic (target f (difference f g) b) := by
  let F := chosenLift f; let G := chosenLift g; let p := phase F G
  let l : C(unitInterval × T n, R n) :=
    ⟨fun x ↦ (1 - (x.1 : ℝ)) • p x.2 + (x.1 : ℝ) • b,
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (p.continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const))⟩
  let H :=
    f.comp ContinuousMap.snd -
      ((model (difference f g)).comp ContinuousMap.snd + (reduce n).comp l)
  refine ⟨{ toContinuousMap := H, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro x
    change
      f x - (model (difference f g) x + reduce n ((1 - (0 : ℝ)) • p x + (0 : ℝ) • b)) = g x
    simp only [sub_zero, one_smul, zero_smul, add_zero]; rw [← downstairs_split F G]; abel
  · intro x
    change
      f x - (model (difference f g) x + reduce n ((1 - (1 : ℝ)) • p x + (1 : ℝ) • b)) =
        f x - (_ + _)
    simp

private abbrev KernelPoints (A : Mat n) :=
  { x : T n // model A x = 0 }

private def kernelPoint (A : Mat n) (hd : A.det ≠ 0) (k : Z n) : KernelPoints A :=
  ⟨reduce n ((realEquiv A hd).symm (inc k)), by
    rw [model_red, ← realEquiv_apply _ hd, ContinuousLinearEquiv.apply_symm_apply, red_int]⟩

private lemma kp_eq (A : Mat n) (hd : A.det ≠ 0) (k l : Z n) :
    kernelPoint A hd k = kernelPoint A hd l ↔
      (Submodule.Quotient.mk k : Z n ⧸ A.toLin'.range) = Submodule.Quotient.mk l := by
  let e := realEquiv A hd; rw [Subtype.ext_iff, Submodule.Quotient.eq]
  change reduce n (e.symm (inc k)) = reduce n (e.symm (inc l)) ↔ _; rw [red_eq]
  constructor
  · rintro ⟨z, hz⟩; use z; change A.mulVec z = k - l
    have eq := congrArg e hz; rw [e.apply_symm_apply, map_add, e.apply_symm_apply] at eq
    change inc k = inc l + realEquiv A hd (inc z) at eq
    rw [realEquiv_apply, lin_int, ← inc_add] at eq; have h := inc_inj eq; rw [h]; abel
  · rintro ⟨z, hz⟩; refine ⟨z, e.injective ?_⟩
    rw [e.apply_symm_apply, map_add, e.apply_symm_apply]
    change inc k = inc l + realEquiv A hd (inc z)
    rw [realEquiv_apply, lin_int, show A.mulVec z = k - l from hz, inc_sub]; abel

private def linearRoots (A : Mat n) (hd : A.det ≠ 0) :
    (Z n ⧸ A.toLin'.range) ≃ KernelPoints A := by
  let h : (Z n ⧸ A.toLin'.range) → KernelPoints A :=
    Quotient.lift (kernelPoint A hd) (fun a b e ↦ (kp_eq A hd a b).mpr (Quotient.sound e))
  apply Equiv.ofBijective h; constructor
  · rintro ⟨u⟩ ⟨v⟩ eq; exact (kp_eq A hd u v).mp eq
  · intro x; let u := repr x.val; have hu : reduce n u = x.val := repr_proj _
    have zero : reduce n (lin A u) = 0 :=
      (model_red A u).symm.trans ((congrArg (model A) hu).trans x.property)
    obtain ⟨z, hz⟩ := ex_int _ zero; refine ⟨Submodule.Quotient.mk z, Subtype.ext ?_⟩
    change reduce n ((realEquiv A hd).symm (inc z)) = x.val
    rw [hz, ← realEquiv_apply _ hd, ContinuousLinearEquiv.symm_apply_apply, hu]

private lemma card_coker (A : Mat n) (h : A.det ≠ 0) :
    Nat.card (Z n ⧸ A.toLin'.range) = A.det.natAbs := by
  let e := LinearEquiv.ofInjective A.toLin' (A.mulVec_injective_of_det_ne_zero h)
  have eq := Submodule.natAbs_det_equiv A.toLin'.range e
  exact eq.symm.trans (congrArg Int.natAbs (LinearMap.det_toLin' A))

lemma target_eq_zero (f : C(T n, T n)) (A : Mat n) (b : R n) (x : T n) :
    f x = target f A b x ↔ model A x + reduce n b = 0 := by
  change f x = f x - (model A x + reduce n b) ↔ _; constructor
  · intro e; exact add_left_cancel ((eq_sub_iff_add_eq.mp e).trans (add_zero _).symm)
  · intro e; rw [e, sub_zero]

private def targetKernel (f : C(T n, T n)) (A : Mat n) :
    Coin f (target f A 0) ≃ KernelPoints A :=
  Equiv.subtypeEquivRight fun x ↦ (target_eq_zero f A 0 x).trans (by rw [red_zero, add_zero])

/-! ## The singular case: a character killing the image -/

private lemma annihilator (A : Mat n) (hd : A.det = 0) :
    ∃ z : Z n, z ≠ 0 ∧ A.transpose.mulVec z = 0 := by
  have hk : ⊥ < A.transpose.toLin'.ker :=
    LinearMap.bot_lt_ker_of_det_eq_zero
      (by rw [LinearMap.det_toLin', Matrix.det_transpose, hd])
  obtain ⟨z, hz, hn⟩ := IsConcreteLE.exists_of_lt hk
  exact ⟨z, fun h ↦ hn (h ▸ Submodule.zero_mem _), hz⟩

/-- **A singular integer torus map has a translate whose image misses zero.**

Let $D$ be a square integer matrix with zero determinant and $T^n=(\mathbb R/\mathbb Z)^n$.
There is a vector $b\in\mathbb R^n$ such that $D x+[b]$ never equals zero on $T^n$. Here $D x$
denotes the map induced by the action of the matrix on real column vectors. Translating
changes the map but not its homotopy class; singularity alone does not make the original zero
set empty.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.3, Proposition 1.30, p. 60 and Proposition 1.33, pp. 61–62, on
covering homotopies and lifting, as background. The avoiding translate for the torus matrix is
derived here. -/
lemma off_image (A : Mat n) (hd : A.det = 0) :
    ∃ b : R n, ∀ x : T n, model A x + reduce n b ≠ 0 := by
  classical
  obtain ⟨z, hz, hk⟩ := annihilator A hd
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by by_contra! h; exact hz (funext h)
  let b : R n := Pi.single i (1 / (2 * (z i : ℝ)))
  have scalar : inc z ⬝ᵥ b = 1 / 2 := by
    rw [dotProduct, Finset.sum_eq_single i]
    · simp [b, inc, show (z i : ℝ) ≠ 0 by exact_mod_cast hi]
    · intro j _ hn; simp [b, hn]
    · simp
  have null (u : R n) : inc z ⬝ᵥ lin A u = 0 := by
    rw [lin_eq, Matrix.dotProduct_mulVec]
    have v : (inc z) ᵥ* realMatrix A = 0 := by
      rw [← Matrix.mulVec_transpose]; change (realMatrix A.transpose).mulVec (inc z) = 0
      rw [← lin_eq, lin_int, hk]; funext j; change ((0 : ℤ) : ℝ) = 0; norm_num
    rw [v, zero_dotProduct]
  refine ⟨b, fun x hx ↦ ?_⟩; obtain ⟨u, rfl⟩ := (red_oq n).surjective x
  rw [model_red, ← red_add] at hx; obtain ⟨k, e⟩ := ex_int _ hx
  have h := congrArg (fun v ↦ inc z ⬝ᵥ v) e
  change inc z ⬝ᵥ inc k = inc z ⬝ᵥ (lin A u + b) at h
  rw [dotProduct_add, null, zero_add, scalar] at h
  have eq : ((z ⬝ᵥ k : ℤ) : ℝ) = 1 / 2 := by simpa [dotProduct, inc] using h
  have bad : (2 : ℤ) * (z ⬝ᵥ k) = 1 := by
    exact_mod_cast (show (2 : ℝ) * ((z ⬝ᵥ k : ℤ) : ℝ) = 1 by linarith)
  omega

/-! ## Counting classes and attaining the minimum -/

def classes (f g : C(T n, T n)) : Setoid (Coin f g) where
  r := Nielsen f g
  iseqv := by
    let e := nielsen_iff (chosenLift f) (chosenLift g)
    exact
      ⟨fun x ↦ (e x x).mpr rfl, fun h ↦ (e _ _).mpr ((e _ _).mp h).symm, fun h j ↦
        (e _ _).mpr (((e _ _).mp h).trans ((e _ _).mp j))⟩

def classEquiv (F : Lift f) (G : Lift g) (hd : (difference f g).det ≠ 0) :
    Quotient (classes f g) ≃ Residues f g := by
  let q : Quotient (classes f g) → Residues f g :=
    Quotient.lift (label F G) (fun x y e ↦ (nielsen_iff F G x y).mp e)
  refine Equiv.ofBijective q ⟨?_, ?_⟩
  · rintro ⟨x⟩ ⟨y⟩ e; exact Quotient.sound ((nielsen_iff F G x y).mpr e)
  · intro a; obtain ⟨x, e⟩ := label_surjective F G hd a; exact ⟨Quotient.mk _ x, e⟩

lemma classEquiv_mk (F : Lift f) (G : Lift g) (hd : (difference f g).det ≠ 0) (x : Coin f g) :
    classEquiv F G hd (Quotient.mk _ x) = label F G x := by rfl

/-- **The determinant counts the Nielsen coincidence classes of two torus maps.**

For continuous maps $f,g:T^n\to T^n$ on a finite-dimensional torus, write $D=A_f-A_g$ for the
difference of their winding matrices. When $\det D\ne0$, the coincidence set modulo Nielsen
equivalence is finite and has $|\det D|$ elements. Here two coincidences are equivalent when
some path between them has endpoint-preservingly homotopic images under $f$ and $g$. The
formula counts classes, not all coincidence points of the given maps.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §2.1, Corollary 2.15, p. 114 (Brouwer’s disk theorem), and §1.3,
Proposition 1.33, pp. 61–62 (covering lifts), as background. The exact class count is derived
here. -/
theorem class_count (f g : C(T n, T n)) (hd : (difference f g).det ≠ 0) :
    Nat.card (Quotient (classes f g)) = (difference f g).det.natAbs :=
  (Nat.card_congr (classEquiv (chosenLift f) (chosenLift g) hd)).trans (card_coker _ hd)

def witnesses (f g : C(T n, T n)) (hd : (difference f g).det ≠ 0) :
    Fin (difference f g).det.natAbs ↪ Coin f g := by
  have e := card_coker _ hd
  have : Finite (Residues f g) :=
    Nat.finite_of_card_ne_zero (e.trans_ne (Int.natAbs_ne_zero.mpr hd))
  exact
    (Finite.equivFinOfCardEq e).symm.toEmbedding.trans
      (Function.Embedding.ofSurjective _ (label_surjective (chosenLift f) (chosenLift g) hd))

lemma sharp (f g : C(T n, T n)) :
    ∃ b : R n,
      let g' := target f (difference f g) b
      g.Homotopic g' ∧
        Finite (Coin f g') ∧ Nat.card (Coin f g') = (difference f g).det.natAbs := by
  let A := difference f g; by_cases h : A.det = 0
  · obtain ⟨b, hb⟩ := off_image A h
    have : IsEmpty (Coin f (target f A b)) :=
      ⟨fun x ↦ hb x.val ((target_eq_zero ..).mp x.property)⟩
    refine ⟨b, target_homotopic f g b, inferInstance, ?_⟩
    change Nat.card (Coin f (target f A b)) = A.det.natAbs; simp [h]
  · let e := (targetKernel f A).trans (linearRoots A h).symm
    have card : Nat.card (Coin f (target f A 0)) = A.det.natAbs :=
      (Nat.card_congr e).trans (card_coker _ h)
    exact
      ⟨0, target_homotopic f g 0,
        Nat.finite_of_card_ne_zero (card.trans_ne (Int.natAbs_ne_zero.mpr h)), card⟩

private lemma count_le (f g : C(T n, T n)) [Finite (Coin f g)] :
    (difference f g).det.natAbs ≤ Nat.card (Coin f g) := by
  by_cases hd : (difference f g).det = 0
  · simp [hd]
  · simpa only [Nat.card_fin] using
      Nat.card_le_card_of_injective _ (witnesses f g hd).injective

/-- **The sharp torus coincidence minimum can be attained with the first map fixed.**

Given continuous maps $f,g:T^n\to T^n$ for $T^n=(\mathbb R/\mathbb Z)^n$, keep $f$ pointwise
fixed and replace $g$ only by a freely homotopic map. The least finite number of coincidence
points obtainable this way is $|\det(A_f-A_g)|$, where the matrices record coordinate
windings. In particular the minimum is attained, and if the determinant vanishes all
coincidences can be removed without changing $f$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §2.1, Corollary 2.15, p. 114 (Brouwer’s disk theorem), and §1.3,
Proposition 1.33, pp. 61–62 (covering lifts), as background. The sharp minimum with one map
fixed is derived here. -/
theorem minimum_fixed_left (f g : C(T n, T n)) :
    IsLeast
      {k : ℕ | ∃ h : C(T n, T n), g.Homotopic h ∧ Finite (Coin f h) ∧ Nat.card (Coin f h) = k}
      (difference f g).det.natAbs := by
  obtain ⟨b, hom, fin, card⟩ := sharp f g
  refine ⟨⟨_, hom, fin, card⟩, ?_⟩; rintro _ ⟨h, e, fin, rfl⟩; have H := count_le f h
  simpa only [difference, ← matrix_homotopy e] using H

/-- **The least coincidence count in two torus homotopy classes is a determinant.**

Let $f,g:T^n\to T^n$ be continuous self-maps of a finite-dimensional torus. Among all pairs of
representatives of their respective free homotopy classes that have finitely many
coincidences, the least number of such points is $|\det(A_f-A_g)|$. Here the $j$th column of a
winding matrix gives the windings of the images of the positive $j$th coordinate loop. Nonzero
determinant forces at least this many distinct points even for a pair with an infinite
coincidence set.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §2.1, Corollary 2.15, p. 114 (Brouwer’s disk theorem), and §1.3,
Proposition 1.33, pp. 61–62 (covering lifts), as background. The exact coincidence minimum is
derived here. -/
theorem minimum (f g : C(T n, T n)) :
    IsLeast
      {k : ℕ |
        ∃ F G : C(T n, T n),
          f.Homotopic F ∧ g.Homotopic G ∧ Finite (Coin F G) ∧ Nat.card (Coin F G) = k}
      (difference f g).det.natAbs := by
  obtain ⟨h, eh, fin, card⟩ := (minimum_fixed_left f g).1
  refine ⟨⟨f, h, .refl f, eh, fin, card⟩, ?_⟩; rintro _ ⟨F, G, e, e', fin, rfl⟩
  have H := count_le F G
  simpa only [difference, ← matrix_homotopy e, ← matrix_homotopy e'] using H

lemma matrix_id (n : ℕ) : windingMatrix (ContinuousMap.id (T n)) = 1 := by
  let F : Lift (ContinuousMap.id (T n)) := ⟨ContinuousMap.id _, fun _ ↦ rfl⟩
  apply matrix_ext; intro z; rw [Matrix.one_mulVec]; have h := lift_shift F 0 z
  change 0 + inc z = 0 + inc _ at h; exact inc_inj (add_left_cancel h).symm

lemma matrix_const (b : T n) : windingMatrix (ContinuousMap.const (T n) b) = 0 := by
  let F : Lift (ContinuousMap.const (T n) b) :=
    ⟨ContinuousMap.const _ (repr b), fun _ ↦ repr_proj _⟩
  apply matrix_ext; intro z; rw [Matrix.zero_mulVec]; have h := lift_shift F 0 z
  change repr b = repr b + inc _ at h; apply inc_inj; change inc _ = inc (0 : Z n)
  rw [show inc (0 : Z n) = 0 from funext fun _ ↦ Int.cast_zero]
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

def fixedPointWitnesses (f : C(T n, T n)) (hd : (windingMatrix f - 1).det ≠ 0) :
    Fin (windingMatrix f - 1).det.natAbs ↪ Function.fixedPoints f := by
  have eq : difference f (ContinuousMap.id (T n)) = windingMatrix f - 1 := by
    rw [difference, matrix_id]
  rw [← eq] at hd ⊢; exact witnesses f _ hd

def affineRoots (A : Mat n) (h : A.det ≠ 0) :
    (Z n ⧸ A.toLin'.range) ≃ { x : T n // model A x = 0 } :=
  linearRoots A h

lemma residue_card (A : Mat n) (h : A.det ≠ 0) :
    Nat.card (Z n ⧸ A.toLin'.range) = A.det.natAbs :=
  card_coker A h

lemma affineRoots_at (A : Mat n) (h : A.det ≠ 0) (u : R n) (z : Z n)
    (hu : ∀ i, ∑ j, (A i j : ℝ) * u j = (z i : ℝ)) :
    (affineRoots A h (Submodule.Quotient.mk z)).val = reduce n u := by
  have e : realEquiv A h u = inc z := by rw [realEquiv_apply]; exact funext hu
  change reduce n ((realEquiv A h).symm (inc z)) = reduce n u
  rw [← e, ContinuousLinearEquiv.symm_apply_apply]


-- The minimum for fixed points is attained by deforming the map, not the identity.
/-- **The least fixed-point count of a torus homotopy class is $|\det(A-I)|$.**

For $T^n=(\mathbb R/\mathbb Z)^n$ and a continuous self-map $f$ with integer winding matrix
$A$, the least finite number of fixed points among maps freely homotopic to $f$ is
$|\det(A-I)|$. This is a minimum in the homotopy class, not a count of the fixed points of $f$
itself. It is zero when $A-I$ is singular; in dimension zero the empty determinant is one.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §2.1, Corollary 2.15, p. 114 (Brouwer’s disk theorem), and §1.3,
Proposition 1.33, pp. 61–62 (covering lifts), as background. The homotopy minimum is derived
here. -/
lemma fixedPoint_minimum (f : C(T n, T n)) :
    IsLeast {k : ℕ | ∃ h : C(T n, T n), f.Homotopic h ∧
      Finite (Function.fixedPoints h) ∧ Nat.card (Function.fixedPoints h) = k}
      (windingMatrix f - 1).det.natAbs := by
  let e (h : C(T n, T n)) : Coin (ContinuousMap.id _) h ≃ Function.fixedPoints h :=
    Equiv.subtypeEquivRight fun _ ↦ eq_comm
  have H := minimum_fixed_left (ContinuousMap.id (T n)) f
  have ed : (difference (ContinuousMap.id (T n)) f).det.natAbs =
      (windingMatrix f - 1).det.natAbs := by
    rw [difference, matrix_id, ← neg_sub (windingMatrix f) 1, Matrix.det_neg, Int.natAbs_mul]
    simp
  rw [← ed]; obtain ⟨h, hom, fin, card⟩ := H.1
  refine ⟨⟨h, hom, (e h).finite_iff.mp fin, (Nat.card_congr (e h)).symm.trans card⟩, ?_⟩
  rintro _ ⟨j, hj, fj, rfl⟩
  exact H.2 ⟨j, hj, (e j).finite_iff.mpr fj, Nat.card_congr (e j)⟩

end TorusCoincidence
