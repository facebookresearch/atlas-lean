/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic

/-!
# A real winding in the two-torus
-/

public noncomputable section
open Set Function Topology
namespace Topology.IrrationalTorus

local notation "T" => UnitAddCircle × UnitAddCircle

abbrev turn (t : ℝ) : UnitAddCircle := t

@[expose]
def winding (a : ℝ) : ℝ →+ T :=
  let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
  q.prod (q.comp (AddMonoidHom.mulLeft a))

abbrev leaf (a : ℝ) := (winding a).range
abbrev transverse (a : ℝ) := AddSubgroup.zmultiples (turn a)

lemma cont_winding (a : ℝ) : Continuous (winding a) :=
  (AddCircle.continuous_mk' 1).prodMk ((AddCircle.continuous_mk' 1).comp
    (continuous_const.mul continuous_id))

lemma period (x : ℝ) : turn x = 0 ↔ ∃ n : ℤ, (n : ℝ) = x := by
  simpa only [zsmul_eq_mul,mul_one] using AddCircle.coe_eq_zero_iff (1:ℝ) (x := x)

lemma equal_turn {x y : ℝ} : turn x = turn y ↔ ∃ n : ℤ, (n : ℝ) = x-y := by
  rw [← period]; change _ ↔ ((x-y : ℝ) : UnitAddCircle) = 0
  rw [AddCircle.coe_sub,sub_eq_zero]

lemma winding_inj {a : ℝ} (ha : Irrational a) : Injective (winding a) := by
  apply (injective_iff_map_eq_zero _).mpr; intro t h
  obtain ⟨m,hm⟩ := (period _).mp (congrArg Prod.fst h)
  obtain ⟨n,hn⟩ := (period _).mp (congrArg Prod.snd h)
  subst t; by_contra ne; apply (irrational_iff_ne_rational a).mp ha n m (by exact_mod_cast ne)
  exact (eq_div_iff ne).mpr hn.symm

lemma turn_int_mul (a : ℝ) (n : ℤ) : turn (a*n) = n • turn a := by
  change ((a*n : ℝ) : UnitAddCircle) = _; rw [mul_comm,← zsmul_eq_mul,AddCircle.coe_zsmul]

lemma lifted_mem (a s : ℝ) (v : UnitAddCircle) : (turn s,v) ∈ leaf a ↔
    v-turn (a*s) ∈ transverse a := by
  constructor
  · rintro ⟨t,e⟩; obtain ⟨n,hn⟩ := equal_turn.mp (congrArg Prod.fst e)
    have ey : turn (a*t) = v := congrArg Prod.snd e
    have k : t = s+n := by linarith
    refine ⟨n,?_⟩; change n • turn a = v-turn (a*s); rw [← ey,k,mul_add,← turn_int_mul]
    rw [show turn (a*s+a*n) = turn (a*s) + turn (a*n) from AddCircle.coe_add ..]; abel
  · rintro ⟨n,h⟩; refine ⟨s+n,Prod.ext ?_ ?_⟩
    · exact equal_turn.mpr ⟨n,by ring⟩
    · change turn (a*(s+n)) = v
      rw [mul_add,show turn (a*s+a*n) = turn (a*s) + turn (a*n) from AddCircle.coe_add ..,
        turn_int_mul]; change n • turn a = v-turn (a*s) at h; rw [h]; abel

/-- **An irrational real winding in the two-torus is injective and dense.**
For irrational $a$, the real parametrization $t\mapsto([t],[at])$ is continuous and injective
and its range is dense. The coordinates are turns, so brackets mean reduction modulo one.

Source: Derived for the example requested in the problem posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§29, Problem 29.3x, printed p. 158; 29.1x(6), p. 157 gives the flow formula. -/
theorem dense_winding {a : ℝ} (ha : Irrational a) : Continuous (winding a) ∧
    Injective (winding a) ∧ Dense (leaf a : Set T) := by
  refine ⟨cont_winding a,winding_inj ha,?_⟩
  have d : DenseRange (fun n : ℤ => n • turn a) := AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa)
  rintro ⟨x,y⟩; obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective x
  let f (n : UnitAddCircle) : T := (turn s,turn (a*s)+n)
  have c : Continuous f := by dsimp [f]; fun_prop
  have h : ∀ n : ℤ, f (n • turn a) ∈ leaf a := fun n => (lifted_mem ..).mpr (by
    simp)
  have cl := d.induction_on (p := fun v => f v ∈ closure (leaf a : Set T))
    (y-turn (a*s)) (isClosed_closure.preimage c) (fun n => subset_closure (h n))
  simpa [f] using cl

end Topology.IrrationalTorus
