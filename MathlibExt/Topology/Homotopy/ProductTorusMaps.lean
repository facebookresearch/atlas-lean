/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Topology.Algebra.Group.CompactOpen
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-! # Homotopy classes of maps between product tori

A continuous map from a product of circles to the circle is the sum of its value at zero,
a finite integer character, and a real-valued phase reduced modulo one. The phase vanishes at
zero, and both it and the finite coefficient vector are unique. Finite support describes the
homotopy class, not necessarily the original function. For a product target each row has finite
support, with no uniform finite set of input coordinates required across rows.

The product map from real coordinates to circle coordinates is used only as an open quotient
map. It need not be a covering. Only the *one-dimensional target* circle cover is used for
lifting. The key point is that all integer vectors supported off one finite set have zero period,
including vectors with infinite support.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
  online edition, §1.3, Proposition 1.33, pp. 61–62, for the classical lifting criterion, and
  Proposition 1.30, p. 60, for homotopy lifting.
  The finite-support normal form and row-finite classification are derived here.
-/

public section

noncomputable section

open Set Function Topology

namespace TorusPhase

variable {I J K : Type*}

private def red : C(I → ℝ, UnitAddTorus I) :=
  ⟨fun x i ↦ ↑(x i), continuous_pi fun i ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp
    (continuous_apply i)⟩

private lemma red_q : IsQuotientMap (red (I := I)) := by
  let h := AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)
  have q : IsOpenQuotientMap ((↑) : ℝ → UnitAddCircle) :=
    ⟨h.surjective, h.isCoveringMap.continuous, h.isCoveringMap.isOpenMap⟩
  exact (IsOpenQuotientMap.piMap (fun _ : I ↦ q)).isQuotientMap

private lemma red_zero : red (0 : I → ℝ) = 0 := rfl

private abbrev inc (z : I → ℤ) : I → ℝ := fun i ↦ (z i : ℝ)

private lemma cast0 (k : ℤ) : ((k : ℝ) : UnitAddCircle) = 0 :=
  (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simp⟩

private lemma red_add (x : I → ℝ) (z : I → ℤ) : red (x + inc z) = red x := by
  funext i; change (↑(x i + (z i : ℝ)) : UnitAddCircle) = _
  rw [AddCircle.coe_add, cast0, add_zero]; rfl

private lemma red_int (z : I → ℤ) : red (inc z) = 0 := funext fun i ↦ cast0 (z i)

private def normalized (f : C(UnitAddTorus I, UnitAddCircle)) : C(I → ℝ, UnitAddCircle) :=
  f.comp red - .const _ (f 0)

private lemma lifted (f : C(UnitAddTorus I, UnitAddCircle)) :
    ∃ F : C(I → ℝ, ℝ), F 0 = 0 ∧ ((↑) : ℝ → UnitAddCircle) ∘ F = normalized f :=
  ((AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts (normalized f) 0 0
    (by change (0 : UnitAddCircle) = f (red 0) - f 0; rw [red_zero, sub_self])).exists

private def F (f : C(UnitAddTorus I, UnitAddCircle)) := (lifted f).choose

private lemma coeF (f : C(UnitAddTorus I, UnitAddCircle)) (x : I → ℝ) :
    (↑(F f x) : UnitAddCircle) = f (red x) - f 0 := congrFun (lifted f).choose_spec.2 x

private lemma integral (v : ℝ) (h : (v : UnitAddCircle) = 0) : ∃ n : ℤ, (n : ℝ) = v := by
  obtain ⟨n, e⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h; exact ⟨n, by simpa using e⟩

private lemma F_zero (f : C(UnitAddTorus I, UnitAddCircle)) : F f 0 = 0 := (lifted f).choose_spec.1

private lemma shift (f : C(UnitAddTorus I, UnitAddCircle)) (z : I → ℤ) (x : I → ℝ) :
    F f (x + inc z) = F f x + F f (inc z) := by
  let l : C(I → ℝ, ℝ) := ⟨fun t ↦ F f (t + inc z),
    (F f).continuous.comp (continuous_id.add continuous_const)⟩
  let r : C(I → ℝ, ℝ) := F f + .const _ (F f (inc z))
  have eq : ((↑) : ℝ → UnitAddCircle) ∘ l = ((↑) : ℝ → UnitAddCircle) ∘ r := by
    funext t; change (↑(F f (t + inc z)) : UnitAddCircle) = ↑(F f t + F f (inc z))
    rw [AddCircle.coe_add, coeF, coeF, coeF, red_add, red_int, sub_self, add_zero]
  have h₀ : l 0 = r 0 := by
    change F f (0 + inc z) = F f 0 + F f (inc z); rw [zero_add, F_zero, zero_add]
  exact congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq l.continuous
    r.continuous eq 0 h₀) x

private lemma integral_period (f : C(UnitAddTorus I, UnitAddCircle)) (z : I → ℤ) :
    ∃ n : ℤ, (n : ℝ) = F f (inc z) := integral _ (by rw [coeF, red_int, sub_self])

private def periods (f : C(UnitAddTorus I, UnitAddCircle)) : (I → ℤ) →+ ℤ := by
  let v (z : I → ℤ) := (integral_period f z).choose
  have hv (z : I → ℤ) : (v z : ℝ) = F f (inc z) := (integral_period f z).choose_spec
  refine { toFun := v, map_zero' := ?_, map_add' := ?_ }
  · have h := hv 0; rw [show inc (0 : I → ℤ) = 0 by funext i; simp [inc], F_zero] at h
    exact_mod_cast h
  · intro z w; apply Int.cast_injective (α := ℝ); rw [Int.cast_add, hv, hv, hv, ← shift]
    congr 1; funext i; exact Int.cast_add ..

private lemma periods_cast (f : C(UnitAddTorus I, UnitAddCircle)) (z : I → ℤ) :
    ((periods f z : ℤ) : ℝ) = F f (inc z) := (integral_period f z).choose_spec

private lemma finite_tail (f : C(UnitAddTorus I, UnitAddCircle)) :
    ∃ S : Finset I, ∀ z : I → ℤ, (∀ i ∈ S, z i = 0) → periods f z = 0 := by
  let U := F f ⁻¹' Ioo (-1 : ℝ) 1
  have ho : IsOpen U := isOpen_Ioo.preimage (F f).continuous
  have hz : (0 : I → ℝ) ∈ U := by change F f 0 ∈ Ioo _ _; rw [F_zero]; constructor <;> norm_num
  obtain ⟨S, V, hV, hsub⟩ := isOpen_pi_iff.mp ho 0 hz
  refine ⟨S, fun z h ↦ ?_⟩
  have e : inc z ∈ U := hsub fun i hi ↦ by simpa [inc, h i hi] using (hV i hi).2
  change -1 < F f (inc z) ∧ F f (inc z) < 1 at e; rw [← periods_cast] at e
  obtain ⟨a, b⟩ := e; have ha : -1 < periods f z := by exact_mod_cast a
  have hb : periods f z < 1 := by exact_mod_cast b
  omega

private def lin {A : Type*} [AddCommGroup A] (m : I →₀ ℤ) (x : I → A) := m.sum fun i k ↦ k • x i

private lemma lin_zero {A : Type*} [AddCommGroup A] (m : I →₀ ℤ) : lin m (0 : I → A) = 0 := by
  simp [lin, Finsupp.sum]

private lemma lin_add {A : Type*} [AddCommGroup A] (m : I →₀ ℤ) (x y : I → A) :
    lin m (x + y) = lin m x + lin m y := by
  simp [lin, Finsupp.sum, smul_add, Finset.sum_add_distrib]

private lemma lin_single {A : Type*} [AddCommGroup A] [DecidableEq I] (m : I →₀ ℤ) (i : I) (a : A) :
    lin m (Pi.single i a) = m i • a := by
  classical
  change ∑ j ∈ m.support, m j • (Pi.single i a : I → A) j = _
  rw [Finset.sum_eq_single i] <;> simp_all [Finsupp.mem_support_iff]

private lemma lin_cont {A : Type*} [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]
    (m : I →₀ ℤ) : Continuous (lin (A := A) m) := by unfold lin Finsupp.sum; fun_prop

private lemma lin_red (m : I →₀ ℤ) (x : I → ℝ) : (↑(lin m x) : UnitAddCircle) = lin m (red x) := by
  unfold lin Finsupp.sum
  change (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) (∑ i ∈ m.support, m i • x i) = _
  simp only [map_sum, map_zsmul]; rfl

private lemma lin_inc (m : I →₀ ℤ) (z : I → ℤ) : lin m (inc z) = (lin m z : ℤ) := by
  simp [lin, Finsupp.sum, inc, zsmul_eq_mul]

private lemma periods_rep (f : C(UnitAddTorus I, UnitAddCircle)) :
    ∃ m : I →₀ ℤ, ∀ z : I → ℤ, periods f z = lin m z := by
  classical
  obtain ⟨S, hS⟩ := finite_tail f
  let val (i : I) := periods f (Pi.single i 1)
  have vs (i : I) (hi : i ∉ S) : val i = 0 :=
    hS _ fun j hj ↦ by rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj hi)]
  let m := Finsupp.onFinset S val (fun i hi ↦ by_contra fun h ↦ hi (vs i h))
  refine ⟨m, fun z ↦ ?_⟩
  let w : I → ℤ := ∑ i ∈ S, z i • (Pi.single i 1 : I → ℤ)
  have wit {j : I} (hj : j ∈ S) : w j = z j := by
    change (∑ i ∈ S, z i • (Pi.single i 1 : I → ℤ)) j = z j
    rw [Finset.sum_apply, Finset.sum_eq_single j] <;> simp_all
  have h := hS (z - w) (fun j hj ↦ sub_eq_zero.mpr (wit hj).symm)
  have hm : m.support ⊆ S := fun i hi ↦ by_contra fun hn ↦ (Finsupp.mem_support_iff.mp hi) (vs i hn)
  rw [map_sub, sub_eq_zero] at h; rw [h]
  change periods f (∑ i ∈ S, z i • (Pi.single i 1 : I → ℤ)) = ∑ i ∈ m.support, m i • z i
  rw [map_sum]; calc
    _ = ∑ i ∈ S, m i • z i := by
      apply Finset.sum_congr rfl; intro i _; rw [map_zsmul]
      change z i * val i = val i * z i; exact mul_comm ..
    _ = _ := (Finset.sum_subset hm (fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi,
      zero_smul])).symm

def coeff (f : C(UnitAddTorus I, UnitAddCircle)) := (periods_rep f).choose

def character (m : I →₀ ℤ) : C(UnitAddTorus I, UnitAddCircle) := ⟨lin m, lin_cont m⟩

theorem character_apply (m : I →₀ ℤ) (x : UnitAddTorus I) :
    character m x = m.sum (fun i k ↦ k • x i) := by rfl

theorem character_zero (m : I →₀ ℤ) : character m 0 = 0 := lin_zero _

theorem character_add (m : I →₀ ℤ) (x y : UnitAddTorus I) :
    character m (x + y) = character m x + character m y := lin_add ..

theorem single_char (i : I) (k : ℤ) (x : UnitAddTorus I) :
    character (Finsupp.single i k) x = k • x i :=
  Finsupp.sum_single_index (h := fun j t ↦ t • x j) (zero_smul ℤ _)

theorem character_single [DecidableEq I] (m : I →₀ ℤ) (i : I) (t : UnitAddCircle) :
    character m (Pi.single i t) = m i • t := lin_single ..

private def residual (f : C(UnitAddTorus I, UnitAddCircle)) : C(I → ℝ, ℝ) :=
  F f - ⟨lin (coeff f), lin_cont _⟩

private lemma residual_constant (f : C(UnitAddTorus I, UnitAddCircle)) :
    FactorsThrough (residual f) red := by
  intro a b eq
  have eq' (i : I) : ((a i - b i : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub]; exact sub_eq_zero.mpr (congrFun eq i)
  choose z hz using fun i ↦ integral _ (eq' i)
  have ab : a = b + inc z := by funext i; change a i = b i + (z i : ℝ); rw [hz]; abel
  change F f a - lin (coeff f) a = F f b - lin (coeff f) b
  have he : periods f z = lin (coeff f) z := (periods_rep f).choose_spec z
  rw [ab, shift, lin_add, ← periods_cast, he, lin_inc]; abel

def phase (f : C(UnitAddTorus I, UnitAddCircle)) : C(UnitAddTorus I, ℝ) :=
  red_q.lift (residual f) (residual_constant f)

private lemma phase_red (f : C(UnitAddTorus I, UnitAddCircle)) (a : I → ℝ) :
    phase f (red a) = F f a - lin (coeff f) a :=
  DFunLike.congr_fun (red_q.lift_comp (residual f) (residual_constant f)) a

def Represents (f : C(UnitAddTorus I, UnitAddCircle)) (m : I →₀ ℤ) (u : C(UnitAddTorus I, ℝ)) :=
  u 0 = 0 ∧ ∀ x, f x = f 0 + character m x + (u x : UnitAddCircle)

theorem represents_iff (f : C(UnitAddTorus I, UnitAddCircle)) (m : I →₀ ℤ)
    (u : C(UnitAddTorus I, ℝ)) : Represents f m u ↔
    u 0 = 0 ∧ ∀ x, f x = f 0 + character m x + (u x : UnitAddCircle) := by rfl

theorem represents (f : C(UnitAddTorus I, UnitAddCircle)) : Represents f (coeff f) (phase f) := by
  constructor
  · rw [← red_zero, phase_red, F_zero, lin_zero, sub_zero]
  · intro x; obtain ⟨a, rfl⟩ := red_q.surjective x
    rw [phase_red, AddCircle.coe_sub, lin_red, coeF]; change _ = f 0 + lin (coeff f) (red a) + _
    abel

private lemma lift_rep {f : C(UnitAddTorus I, UnitAddCircle)} {m : I →₀ ℤ}
    {u : C(UnitAddTorus I, ℝ)} (h : Represents f m u) (a : I → ℝ) :
    F f a = lin m a + u (red a) := by
  let g : C(I → ℝ, ℝ) := ⟨fun a ↦ lin m a + u (red a),
    (lin_cont m).add (u.continuous.comp red.continuous)⟩
  have e : ((↑) : ℝ → UnitAddCircle) ∘ F f = ((↑) : ℝ → UnitAddCircle) ∘ g := by
    funext v; change (↑(F f v) : UnitAddCircle) = ↑(lin m v + u (red v))
    rw [coeF, AddCircle.coe_add, lin_red, h.2 (red v)]; change _ = character m (red v) + _; abel
  have h₀ : F f 0 = g 0 := by
    change _ = lin m 0 + u (red 0); rw [F_zero, red_zero, h.1, lin_zero, add_zero]
  exact congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq (F f).continuous
    g.continuous e 0 h₀) a

theorem unique {f : C(UnitAddTorus I, UnitAddCircle)} {m : I →₀ ℤ} {u : C(UnitAddTorus I, ℝ)}
    (h : Represents f m u) : m = coeff f ∧ u = phase f := by
  have sep (z : I → ℤ) : lin m z = lin (coeff f) z := by
    have he := lift_rep h (inc z); rw [red_int, h.1, add_zero, ← periods_cast, lin_inc] at he
    have e : periods f z = lin m z := by exact_mod_cast he
    exact e.symm.trans ((periods_rep f).choose_spec z)
  have eq : m = coeff f := by
    classical
    ext i; have he := sep (Pi.single i 1); rw [lin_single, lin_single] at he; simpa using he
  subst m; refine ⟨rfl, ContinuousMap.ext fun x ↦ ?_⟩; obtain ⟨a, rfl⟩ := red_q.surjective x
  rw [phase_red, lift_rep h]; abel

/-- **A finite winding character and a unique real phase for a map out of a product torus.**

Let $T=\mathbb R/\mathbb Z$ and let $I$ be any index set. For every continuous map $f:T^I\to T$
there is exactly one pair consisting of a finitely supported integer family $m$ and a
continuous function $u:T^I\to\mathbb R$ with $u(0)=0$ such that $f(x)=f(0)+\sum_i m_i
x_i+[u(x)]$. Brackets denote reduction modulo one. The phase may depend on infinitely many
coordinates; only the winding character is required to have finite support.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.33, pp. 61–62, for the lifting criterion. The
product-torus normal form is derived here using the circle covering, not an assumed universal
cover of the product. -/
theorem normal_form (f : C(UnitAddTorus I, UnitAddCircle)) :
    ∃! v : (I →₀ ℤ) × C(UnitAddTorus I, ℝ), Represents f v.1 v.2 :=
  ⟨(coeff f, phase f), represents f, fun _ h ↦ Prod.ext (unique h).1 (unique h).2⟩

theorem coeff_character (m : I →₀ ℤ) : coeff (character m) = m := by
  refine (unique (u := 0) (f := character m) (m := m) ⟨rfl, fun x ↦ ?_⟩).1.symm
  change _ = lin m (0 : UnitAddTorus I) + _ + ((0 : ℝ) : UnitAddCircle)
  rw [lin_zero, zero_add, AddCircle.coe_zero, add_zero]

theorem hom_char (f : C(UnitAddTorus I, UnitAddCircle)) : f.Homotopic (character (coeff f)) := by
  obtain ⟨c, hc⟩ := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).surjective (f 0)
  refine ⟨{
    toFun := fun z ↦ character (coeff f) z.2 +
      (((1 - (z.1 : ℝ)) * (c + phase f z.2) : ℝ) : UnitAddCircle)
    continuous_toFun := by fun_prop
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro x; change _ + (↑((1 - (0 : ℝ)) * (c + phase f x)) : UnitAddCircle) = _
    rw [sub_zero, one_mul, AddCircle.coe_add, hc, (represents f).2 x]; abel
  · intro x; simp

private lemma lift_diff {f g : C(UnitAddTorus I, UnitAddCircle)} (he : f.Homotopic g) :
    ∃ u : C(UnitAddTorus I, ℝ), ∀ x, (u x : UnitAddCircle) = g x - f x := by
  obtain ⟨h⟩ := he
  let H : C(unitInterval × UnitAddTorus I, UnitAddCircle) :=
    ⟨fun z ↦ h z - f z.2, h.continuous.sub (f.continuous.comp continuous_snd)⟩
  have start (a : UnitAddTorus I) :
      H (0, a) = ((↑) : ℝ → UnitAddCircle) ((0 : C(UnitAddTorus I, ℝ)) a) := by
    change h (0, a) - f a = (↑(0 : ℝ) : UnitAddCircle)
    rw [show h (0, a) = f a from h.map_zero_left a, sub_self]; rfl
  let L := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftHomotopy H 0 start
  refine ⟨⟨fun x ↦ L (1, x), L.continuous.comp (continuous_const.prodMk continuous_id)⟩, fun x ↦ ?_⟩
  exact (congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftHomotopy_lifts H 0 start) (1, x)).trans
    (congrArg (· - f x) (h.map_one_left x))

/-- **Coordinate winding numbers classify circle-valued maps on a product torus.**

Two arbitrary continuous maps $T^I\to T$, where $T=\mathbb R/\mathbb Z$ and the domain has the
product topology, are freely homotopic if and only if their finitely supported integer
coefficient vectors agree. Equivalently it is enough to test the windings on the individual
coordinate circles at zero. Neither equality of base values nor a finite index set is assumed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.33, pp. 61–62, for the lifting criterion. The
criterion in terms of the finite coefficient vector is derived here; homotopy lifting for the
circle cover is Proposition 1.30, p. 60. -/
theorem homotopic_iff (f g : C(UnitAddTorus I, UnitAddCircle)) :
    f.Homotopic g ↔ coeff f = coeff g := by
  constructor
  · intro h; obtain ⟨v, hv⟩ := lift_diff h
    let u : C(UnitAddTorus I, ℝ) := phase f + v - .const _ (v 0)
    apply (unique (f := g) (m := coeff f) (u := u) ?_).1; constructor
    · change phase f 0 + v 0 - v 0 = 0; rw [(represents f).1]; abel
    · intro x; change _ = g 0 + character (coeff f) x + (↑(phase f x + v x - v 0) : UnitAddCircle)
      rw [AddCircle.coe_sub, AddCircle.coe_add, hv, hv]
      have hf := (represents f).2 x; abel_nf at *; grind
  · intro h; exact (hom_char f).trans (h ▸ (hom_char g).symm)

def axis (i : I) : Path (0 : UnitAddTorus I) 0 := by
  classical
  exact ⟨⟨fun t ↦ Pi.single i (↑(t : ℝ) : UnitAddCircle),
    (continuous_single (A := fun _ : I ↦ UnitAddCircle) i).comp
      ((AddCircle.continuous_mk' _).comp continuous_subtype_val)⟩,
    by simp [Pi.single_zero], by simp [AddCircle.coe_period, Pi.single_zero]⟩

/-- **Each coefficient is the winding along one coordinate circle.**

For a continuous map $f:T^I\to T$, go once in the positive direction around coordinate $i$ of
the product torus, holding every other coordinate at zero. The winding number of the resulting
loop at $f(0)$ is the $i$th coefficient of the finite integer character of $f$. This fixes the
sign convention and does not require $f(0)=0$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.33, pp. 61–62, for the lifting criterion. The
coefficient readback uses the positive generator of the circle as in §1.1, Theorem 1.7, pp.
29–30; its application to product tori is derived here. -/
theorem coeff_winding (f : C(UnitAddTorus I, UnitAddCircle)) (i : I) :
    coeff f i = AddCircle.windingNumber (.of (.mk ((axis i).map f.continuous))) := by
  classical
  obtain ⟨c, hc⟩ := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).surjective (f 0)
  let L : C(unitInterval, ℝ) :=
    ⟨fun t ↦ (coeff f i : ℝ) * (t : ℝ) + phase f (axis i t) + c, by fun_prop⟩
  have proj : ((↑) : ℝ → UnitAddCircle) ∘ L = (axis i).map f.continuous := by
    funext t; change (↑((coeff f i : ℝ) * (t : ℝ) + phase f (axis i t) + c) : UnitAddCircle) = _
    rw [AddCircle.coe_add, AddCircle.coe_add, hc, ← zsmul_eq_mul, AddCircle.coe_zsmul]
    change _ = f (axis i t); rw [(represents f).2 (axis i t)]
    change _ = f 0 + lin (coeff f) (Pi.single i _) + _; rw [lin_single]; abel
  have H := AddCircle.windingNumber_eq_div ((axis i).map f.continuous) L proj
  apply Int.cast_injective (α := ℝ); rw [H]
  change _ = ((coeff f i : ℝ) * (1 : unitInterval).val + phase f (axis i 1) + c -
    ((coeff f i : ℝ) * (0 : unitInterval).val + phase f (axis i 0) + c)) / 1
  simp [(axis i).source, (axis i).target]

/-- **An additive map between a product torus and the circle is its winding character.**

If a continuous map $f:T^I\to T$ preserves addition, then $f(x)=\sum_i m_i x_i$ for its finite
winding vector $m$, as an equality of functions, not only up to homotopy. Its normalized real
phase is additive and must vanish: a continuous real-valued additive function on the compact
product torus has bounded image.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.33, pp. 61–62, for the lifting criterion. The
elimination of the real phase by compactness is derived here. -/
theorem additive_rigid (f : C(UnitAddTorus I, UnitAddCircle)) (add : ∀ x y, f (x + y) = f x + f y) :
    f = character (coeff f) := by
  have f₀ : f 0 = 0 := by have h := add 0 0; simpa using h
  let U := phase f
  have hU (x : UnitAddTorus I) : ((U x : ℝ) : UnitAddCircle) = f x - character (coeff f) x := by
    have h := (represents f).2 x; rw [f₀, zero_add] at h; exact eq_sub_of_add_eq' h.symm
  have Uadd (x y : UnitAddTorus I) : U (x + y) = U x + U y := by
    have hc : Continuous (fun t : UnitAddTorus I ↦ U (x + t)) :=
      U.continuous.comp (continuous_const.add continuous_id)
    have hc' : Continuous (fun t : UnitAddTorus I ↦ U x + U t) := continuous_const.add U.continuous
    have base : ((↑) : ℝ → UnitAddCircle) ∘ (fun t ↦ U (x + t)) =
        ((↑) : ℝ → UnitAddCircle) ∘ (fun t ↦ U x + U t) := by
      funext t; change ((U (x + t) : ℝ) : UnitAddCircle) = ↑(U x + U t)
      rw [AddCircle.coe_add, hU, hU, hU, add, character_add]; abel
    exact congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq hc hc' base 0
      (by rw [add_zero, show U 0 = 0 from (represents f).1, add_zero])) y
  let H : UnitAddTorus I →+ ℝ := { toFun := U, map_zero' := (represents f).1, map_add' := Uadd }
  obtain ⟨M, hM⟩ := (isCompact_range U.continuous).bddAbove
  have nonpos (x : UnitAddTorus I) : H x ≤ 0 := by
    by_contra! hh; obtain ⟨n, hn⟩ := exists_nat_gt (M / H x)
    have hb : H (n • x) ≤ M := hM (mem_range_self _); rw [map_nsmul, nsmul_eq_mul] at hb
    exact (not_lt_of_ge hb) ((div_lt_iff₀ hh).mp hn)
  apply ContinuousMap.ext; intro x
  have hz : H x = 0 := le_antisymm (nonpos x) (by simpa using nonpos (-x))
  have h := (represents f).2 x
  simpa only [f₀, zero_add, show phase f x = 0 from hz, AddCircle.coe_zero, add_zero] using h

private abbrev ev (j : J) : C(UnitAddTorus J, UnitAddCircle) := ContinuousMap.eval j

def rows (f : C(UnitAddTorus I, UnitAddTorus J)) (j : J) : I →₀ ℤ := coeff ((ev j).comp f)

def model (m : J → I →₀ ℤ) : C(UnitAddTorus I, UnitAddTorus J) :=
  ContinuousMap.pi fun j ↦ character (m j)

theorem model_apply (m : J → I →₀ ℤ) (x : UnitAddTorus I) (j : J) :
    model m x j = character (m j) x := by rfl

theorem rows_model (m : J → I →₀ ℤ) : rows (model m) = m := funext fun j ↦ coeff_character (m j)

theorem matrix_iff (f g : C(UnitAddTorus I, UnitAddTorus J)) :
    f.Homotopic g ↔ rows f = rows g := by
  constructor
  · intro h; funext j; apply (homotopic_iff ..).mp
    exact (ContinuousMap.Homotopic.refl (ev j)).comp h
  · intro h
    have component (j : J) := (homotopic_iff ((ev j).comp f) ((ev j).comp g)).mpr (congrFun h j)
    let H (j : J) := (component j).some
    exact ⟨{
      toFun := fun z j ↦ H j z
      continuous_toFun := continuous_pi fun j ↦ (H j).continuous
      map_zero_left := fun x ↦ funext fun j ↦ (H j).map_zero_left x
      map_one_left := fun x ↦ funext fun j ↦ (H j).map_one_left x }⟩

abbrev classSetoid (I J : Type*) : Setoid C(UnitAddTorus I, UnitAddTorus J) :=
  ⟨_, ContinuousMap.Homotopic.equivalence⟩

/-- **Maps between product tori up to homotopy are row-finite integer matrices.**

For any index sets $I,J$, the free homotopy classes of continuous maps $T^I\to T^J$, with
$T=\mathbb R/\mathbb Z$, are in bijection with families of finitely supported integer rows
indexed by $J$. The row at $j$ is the winding vector after projecting to output coordinate $j$.
Conversely each matrix has a representative given by the corresponding finite sum in every
output coordinate. There need not be a single finite set of columns supporting all rows.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.33, pp. 61–62, for the lifting criterion. The
row-finite classification without finite-dimensional or CW assumptions is derived here. -/
def classes (I J : Type*) : Quotient (classSetoid I J) ≃ (J → I →₀ ℤ) where
  toFun := Quotient.lift rows fun _ _ h ↦ (matrix_iff ..).mp h
  invFun m := Quotient.mk _ (model m)
  left_inv := by rintro ⟨f⟩; exact Quotient.sound ((matrix_iff ..).mpr (rows_model _))
  right_inv := rows_model

@[expose] def rowProduct (b : K → J →₀ ℤ) (a : J → I →₀ ℤ) (k : K) : I →₀ ℤ :=
  (b k).sum fun j v ↦ v • a j

private def evalHom (x : UnitAddTorus I) : (I →₀ ℤ) →+ UnitAddCircle :=
  Finsupp.liftAddHom fun i ↦ zmultiplesHom _ (x i)

private lemma lin_product (b : J →₀ ℤ) (a : J → I →₀ ℤ) (x : UnitAddTorus I) :
    character (b.sum fun j v ↦ v • a j) x = character b (model a x) := by
  change evalHom x (b.sum fun j v ↦ v • a j) = _; rw [map_finsuppSum]; simp only [map_zsmul]; rfl

private lemma hom_model (f : C(UnitAddTorus I, UnitAddTorus J)) : f.Homotopic (model (rows f)) :=
  (matrix_iff ..).mpr (rows_model _).symm

/-- **Composition of product-torus maps multiplies their row-finite winding matrices.**

Suppose $f:T^I\to T^J$ and $g:T^J\to T^K$ are continuous. The $k$th row of the winding matrix
of $g\circ f$ is the finite sum of rows of $f$ weighted by the corresponding entries in row $k$
of $g$. Thus the matrix of the outer map multiplies that of the inner map on the left. Each sum
and each resulting row is finite, even when there are infinitely many nonzero columns across
the whole matrix.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.33, pp. 61–62, for the lifting criterion. The
composition law is derived here by composing the character representatives. -/
theorem rows_comp (g : C(UnitAddTorus J, UnitAddTorus K)) (f : C(UnitAddTorus I, UnitAddTorus J)) :
    rows (g.comp f) = rowProduct (rows g) (rows f) := by
  have step := (matrix_iff ..).mp ((hom_model g).comp (hom_model f))
  have eq : (model (rows g)).comp (model (rows f)) = model (rowProduct (rows g) (rows f)) := by
    ext x k; exact (lin_product (rows g k) (rows f) x).symm
  exact step.trans ((congrArg rows eq).trans (rows_model _))

theorem rows_id (j : I) : rows (ContinuousMap.id (UnitAddTorus I)) j = Finsupp.single j 1 := by
  have h : (ev j).comp (ContinuousMap.id (UnitAddTorus I)) = character (Finsupp.single j 1) :=
    ContinuousMap.ext fun x ↦ by rw [single_char, one_zsmul]; rfl
  unfold rows; rw [h, coeff_character]


theorem character_add_coeff (m n : I →₀ ℤ) (x : UnitAddTorus I) :
    character (m + n) x = character m x + character n x :=
  (evalHom x).map_add m n

theorem add_coordinates (f g : C(UnitAddTorus I, UnitAddCircle)) :
    coeff (f + g) = coeff f + coeff g ∧ phase (f + g) = phase f + phase g := by
  have h : Represents (f + g) (coeff f + coeff g) (phase f + phase g) := by
    refine ⟨?_, fun x ↦ ?_⟩
    · change phase f 0 + phase g 0 = 0; rw [(represents f).1, (represents g).1, add_zero]
    · change f x + g x = (f 0 + g 0) + character (coeff f + coeff g) x +
        (↑(phase f x + phase g x) : UnitAddCircle)
      rw [character_add_coeff, AddCircle.coe_add, (represents f).2 x, (represents g).2 x]; abel
  exact ⟨(unique h).1.symm, (unique h).2.symm⟩

def coeffHom : C(UnitAddTorus I, UnitAddCircle) →+ (I →₀ ℤ) where
  toFun := coeff
  map_zero' := by
    have h := (add_coordinates (0 : C(UnitAddTorus I, UnitAddCircle)) 0).1; simpa using h
  map_add' f g := (add_coordinates f g).1

theorem coeffHom_apply (f : C(UnitAddTorus I, UnitAddCircle)) : coeffHom f = coeff f := by rfl

theorem ker_iff_null (f : C(UnitAddTorus I, UnitAddCircle)) :
    f ∈ (coeffHom (I := I)).ker ↔ f.Homotopic 0 := by
  rw [homotopic_iff]; change coeff f = 0 ↔ coeff f = coeff 0
  rw [show coeff (0 : C(UnitAddTorus I, UnitAddCircle)) = 0 from coeffHom.map_zero]

/-- **Circle-valued homotopy classes on a product torus form a direct sum of integers.**

Under pointwise addition, the group of continuous maps $T^I\to T$ modulo the subgroup of
nullhomotopic maps is isomorphic to $\bigoplus_{i\in I}\mathbb Z$. The isomorphism sends a map
to its coordinate windings; the inverse class is represented by the corresponding finite
character. For infinite $I$ this direct sum is not the full group of all integer families.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.33, pp. 61–62, for the lifting criterion. The
additive quotient description is derived here from the normalized phase and finite-period
argument. -/
def scalarClasses (I : Type*) : C(UnitAddTorus I, UnitAddCircle) ⧸ (coeffHom (I := I)).ker ≃+
    (I →₀ ℤ) := QuotientAddGroup.quotientKerEquivOfSurjective coeffHom
      (fun m ↦ ⟨character m, coeff_character m⟩)

end TorusPhase
