/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.CWComplex.HalfLadder
public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.Retraction
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PiOneMapComposition
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
import MathlibExt.Topology.Sphere.ContinuousLinearEquiv
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The one-sided ladder shift on the fundamental group -/

noncomputable section
open Set Topology Metric Function FundamentalGroup CategoryTheory
open scoped unitInterval
namespace HalfLadder

private lemma square_spec (v : sphere (0 : ℝ × ℝ) 1) :
    |v.val.1| ≤ 1 ∧ |v.val.2| ≤ 1 ∧ (|v.val.1| = 1 ∨ |v.val.2| = 1) := by
  have eq : max |v.val.1| |v.val.2| = 1 := mem_sphere_zero_iff_norm.mp v.2
  have h := max_le_iff.mp eq.le
  rcases le_total |v.val.1| |v.val.2| with h' | h'
  · exact ⟨h.1, h.2, Or.inr ((max_eq_right h').symm.trans eq)⟩
  · exact ⟨h.1, h.2, Or.inl ((max_eq_left h').symm.trans eq)⟩

private def first : C(sphere (0 : ℝ × ℝ) 1, carrier) where
  toFun v := ⟨((v.val.1 + 1) / 2, (v.val.2 + 1) / 2), by
    obtain ⟨hx, hy, h⟩ := square_spec v; have xx := abs_le.mp hx; have yy := abs_le.mp hy
    refine ⟨by linarith, ⟨by linarith, by linarith⟩, ?_⟩
    rcases h with h | h
    · left; rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with h | h
      · exact ⟨1, by rw [h]; norm_num⟩
      · exact ⟨0, by rw [h]; norm_num⟩
    · right; rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with h | h
      · right; rw [h]; norm_num
      · left; rw [h]; norm_num⟩
  continuous_toFun := by fun_prop

private def readFirst : C(carrier, sphere (0 : ℝ × ℝ) 1) where
  toFun z := ⟨(2 * min z.val.1 1 - 1, 2 * z.val.2 - 1), by
    apply mem_sphere_zero_iff_norm.mpr
    change max |2 * min z.val.1 1 - 1| |2 * z.val.2 - 1| = 1
    have hx := z.2.1; have yy := z.2.2.1
    have m0 : 0 ≤ min z.val.1 1 := le_min hx zero_le_one
    have m1 := min_le_right z.val.1 (1 : ℝ)
    have a : |2 * min z.val.1 1 - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have b : |2 * z.val.2 - 1| ≤ 1 := abs_le.mpr ⟨by linarith [yy.1], by linarith [yy.2]⟩
    apply le_antisymm (max_le a b)
    rcases z.2.2.2 with ⟨n, hn⟩ | h | h
    · apply le_max_of_le_left; rw [← hn]; cases n <;> norm_num
    · apply le_max_of_le_right; rw [h]; norm_num
    · apply le_max_of_le_right; rw [h]; norm_num⟩
  continuous_toFun := by fun_prop

private lemma first_split : readFirst.comp first = ContinuousMap.id _ := by
  ext1 v; apply Subtype.ext; have hx := (abs_le.mp (square_spec v).1).2
  refine Prod.ext ?_ ?_
  · change 2 * min ((v.val.1 + 1) / 2) 1 - 1 = v.val.1
    rw [min_eq_left (by linarith)]; ring
  · change 2 * ((v.val.2 + 1) / 2) - 1 = v.val.2; ring

private def corner : sphere (0 : ℝ × ℝ) 1 := ⟨(-1, -1), by
  apply mem_sphere_zero_iff_norm.mpr; change max |(-1 : ℝ)| |(-1 : ℝ)| = 1; norm_num⟩
private lemma first_corner : first corner = origin := by
  apply Subtype.ext; apply Prod.ext <;> norm_num [first, corner, origin]

private lemma compose_at {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {x : X} {y : Y} {z : Z} (f : C(X, Y)) (g : C(Y, Z))
    (a : f x = y) (b : g y = z) : (mapOfEq g b).comp (mapOfEq f a) =
      mapOfEq (g.comp f) ((congrArg g a).trans b) := (mapOfEq_comp f g a b _).symm

private lemma split_at {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : C(X, Y)) (g : C(Y, X)) (a : f x = y) (b : g y = x)
    (h : g.comp f = ContinuousMap.id X) : LeftInverse (mapOfEq g b) (mapOfEq f a) := by
  intro t; exact DFunLike.congr_fun (((compose_at f g a b).trans
    (mapOfEq_congr h _ rfl)).trans (mapOfEq_id x rfl)) t

private def circleCoord : sphere (0 : ℝ × ℝ) 1 ≃ₜ UnitAddCircle :=
  Complex.equivRealProdCLM.symm.unitSphereHomeomorph.trans
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm

@[expose] public def lower (k : ℕ) :
    FundamentalGroup carrier origin →* FundamentalGroup carrier origin :=
  mapOfEq (retreat k) (retreat_origin k)

-- Return from the right-shifted basepoint along the bottom rail. Its image under
-- the truncated left shift is the constant path, which is essential to the splitting.
public def returnRail (k : ℕ) : Path (advance k origin) origin where
  toFun t := ⟨((1 - (t : ℝ)) * k, 0), mul_nonneg (sub_nonneg.mpr t.2.2) (Nat.cast_nonneg _),
    by simp, Or.inr (Or.inl rfl)⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (Prod.ext (by change (1 - (0 : ℝ)) * k = 0 + k; ring) rfl)
  target' := Subtype.ext (Prod.ext (by change (1 - (1 : ℝ)) * k = 0; ring) rfl)

public def upper (k : ℕ) : FundamentalGroup carrier origin →* FundamentalGroup carrier origin :=
  (fundamentalGroupMulEquivOfPath (returnRail k)).toMonoidHom.comp
    (FundamentalGroup.map (advance k) origin)

@[simp] public theorem returnRail_apply (k : ℕ) (t : I) :
    ((returnRail k) t).val = ((1 - (t : ℝ)) * k, 0) := by rfl

public theorem upper_apply (k : ℕ) (q : FundamentalGroup carrier origin) : upper k q =
    fundamentalGroupMulEquivOfPath (returnRail k) (FundamentalGroup.map (advance k) origin q) := by
  rfl

private lemma lower_upper (k : ℕ) : LeftInverse (lower k) (upper k) := by
  intro q
  let ha := retreat_advance k origin; let hb := retreat_origin k
  change mapOfEq (retreat k) hb (fundamentalGroupMulEquivOfPath (returnRail k) _) = _
  rw [mapOfEq_fundamentalGroupMulEquivOfPath _ ha hb]
  have eq : ((returnRail k).map (retreat k).continuous).cast ha.symm hb.symm =
      Path.refl origin := by
    apply Path.ext; funext t; apply Subtype.ext; refine Prod.ext ?_ rfl
    change max ((1 - (t : ℝ)) * k - k) 0 = 0
    exact max_eq_right (by nlinarith [mul_nonneg t.2.1 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  rw [eq, fundamentalGroupMulEquivOfPath_refl, ← mapOfEq_rfl (advance k) origin]
  exact split_at (advance k) (retreat k) rfl ha (proper_split k).2.2 q

private def rung (t : I) : carrier := ⟨(0, (t : ℝ)), by simp [carrier, t.2.1, t.2.2]⟩
private lemma rung_cont : Continuous rung :=
  (continuous_const.prodMk continuous_subtype_val).subtype_mk _

private lemma kill_bounded {k : ℕ} (p : Path origin origin)
    (h : ∀ t, (p t).val.1 ≤ k) : lower k (fromPath (Path.Homotopic.Quotient.mk p)) = 1 := by
  let v : Path (0 : I) 0 :=
    { toFun := fun t ↦ ⟨(p t).val.2, (p t).2.2.1⟩
      continuous_toFun := (continuous_subtype_val.snd.comp p.continuous).subtype_mk _
      source' := Subtype.ext (congrArg (fun z : carrier ↦ z.val.2) p.source)
      target' := Subtype.ext (congrArg (fun z : carrier ↦ z.val.2) p.target) }
  let f : C(I, carrier) := ⟨rung, rung_cont⟩
  have e : (p.map (retreat k).continuous).cast (retreat_origin k).symm (retreat_origin k).symm =
      (v.map f.continuous).cast (by rfl : origin = f 0) (by rfl : origin = f 0) := by
    apply Path.ext; funext t; apply Subtype.ext
    exact Prod.ext (max_eq_right (sub_nonpos.mpr (h t))) rfl
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have hv : fromPath (Path.Homotopic.Quotient.mk v) = (1 : FundamentalGroup I 0) :=
    Subsingleton.elim _ _
  have eq : lower k (fromPath (Path.Homotopic.Quotient.mk p)) =
      mapOfEq f (show f 0 = origin by rfl) (fromPath (Path.Homotopic.Quotient.mk v)) := by
    apply End.ext; rw [lower, mapOfEq_apply, mapOfEq_apply]
    exact (congrArg Path.Homotopic.Quotient.mk e)
  rw [eq, hv, map_one]

/-- **Every based loop on the half-ladder is killed by a sufficiently large left shift.**
A loop has bounded horizontal coordinate. Once translated sufficiently far left its entire
image lies on the first rung, which is an interval. This is a statement about every class
of the actual fundamental group; it does not assume or choose a free basis.

Source: Derived here for the example posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.A, Exercise 5, p. 86. -/
public theorem eventually_killed (q : FundamentalGroup carrier origin) :
    ∃ N : ℕ, ∀ k ≥ N, lower k q = 1 := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective q.asHom
  have eq : fromPath (Path.Homotopic.Quotient.mk p) = q := End.ext hp
  obtain ⟨M, hM⟩ := (isCompact_range (continuous_subtype_val.fst.comp p.continuous)).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt M
  refine ⟨N, fun k hk ↦ eq ▸ kill_bounded p (fun t ↦ ?_)⟩
  exact (hM (mem_range_self t)).trans (hN.le.trans (by exact_mod_cast hk))

/-- **The first square supplies a split infinite cyclic subgroup killed by the left shift.**
The square boundary is a retract of the half-ladder: truncate the first coordinate at one.
Its fundamental group therefore gives a copy of the integers with a left inverse, while
shifting left sends the entire square boundary into the initial rung.

Source: Derived from the graph construction for the exercise posed in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.A, Exercise 5, p. 86. -/
public theorem first_square : ∃ (j : Multiplicative ℤ →* FundamentalGroup carrier origin)
    (w : FundamentalGroup carrier origin →* Multiplicative ℤ), LeftInverse w j ∧
    ∀ t, lower 1 (j t) = 1 := by
  let e := circleCoord
  let b := e corner
  let wind := AddCircle.windingNumberIso b
  let fromCircle := mapOfEq (x := b) (y := corner) (e.symm : C(UnitAddCircle, _))
    (e.symm_apply_apply corner)
  let toCircle := FundamentalGroup.map (e : C(_, UnitAddCircle)) corner
  have circ : LeftInverse toCircle fromCircle := by
    change LeftInverse (FundamentalGroup.map (e : C(_, UnitAddCircle)) corner) fromCircle
    rw [← mapOfEq_rfl (e : C(_, UnitAddCircle)) corner]
    exact split_at _ _ _ _ (by ext1 t; exact e.apply_symm_apply t)
  have hbase : readFirst origin = corner := by
    rw [← first_corner]; exact DFunLike.congr_fun first_split corner
  let j := mapOfEq first first_corner
  let w := mapOfEq readFirst hbase
  have hw : LeftInverse w j := split_at first readFirst first_corner hbase first_split
  refine ⟨j.comp (fromCircle.comp wind.symm.toMonoidHom),
    wind.toMonoidHom.comp (toCircle.comp w), fun t ↦ ?_, fun t ↦ ?_⟩
  · exact (congrArg (fun u ↦ wind (toCircle u)) (hw _)).trans
      ((congrArg wind (circ _)).trans (wind.apply_symm_apply t))
  · let u := fromCircle (wind.symm t)
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective u.asHom
    let v := (p.map first.continuous).cast first_corner.symm first_corner.symm
    have ev : j u = fromPath (Path.Homotopic.Quotient.mk v) := by
      apply End.ext; rw [show j = mapOfEq first first_corner from rfl, mapOfEq_apply]
      rw [← hp]; rfl
    change lower 1 (j u) = 1; rw [ev]; apply kill_bounded
    intro s; change ((p s).val.1 + 1) / 2 ≤ (1 : ℕ)
    have h := (abs_le.mp (square_spec (p s)).1).2; norm_num; linarith

private lemma first_kernel : ∃ q : FundamentalGroup carrier origin, q ≠ 1 ∧ lower 1 q = 1 := by
  obtain ⟨j, _, hj, hk⟩ := first_square; obtain ⟨z, hz⟩ := exists_ne (1 : Multiplicative ℤ)
  exact ⟨j z, fun e ↦ hz (hj.injective (e.trans j.map_one.symm)), hk z⟩

private lemma lower_add (m n : ℕ) (q : FundamentalGroup carrier origin) :
    lower (m + n) q = lower m (lower n q) := by
  have e := compose_at (retreat n) (retreat m) (retreat_origin n) (retreat_origin m)
  exact DFunLike.congr_fun ((mapOfEq_congr (retreat_add m n) (retreat_origin _) _).trans e.symm) q
private lemma lower_zero (q : FundamentalGroup carrier origin) : lower 0 q = q := by
  have e : retreat 0 = ContinuousMap.id _ := by
    ext1 z; apply Subtype.ext; refine Prod.ext ?_ rfl
    change max (z.val.1 - (0 : ℕ)) 0 = z.val.1; simp [max_eq_left z.2.1]
  exact DFunLike.congr_fun
    ((mapOfEq_congr e (retreat_origin _) rfl).trans (mapOfEq_id origin rfl)) q

/-- **The half-ladder has split self-maps neither of which induces an isomorphism on loops.**
Right translation followed by truncating one square on the left is exactly the identity. On the
based fundamental group, transport the shifted basepoint back along the bottom rail. The
truncated shift is surjective but not injective;
the right shift is injective but not surjective. A nonidentity class from the first square
lies in the kernel of the truncated shift.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.A, Exercise 5, p. 86. The proper half-ladder example is constructed here. -/
public theorem split_not_invertible : LeftInverse (lower 1) (upper 1) ∧ Surjective (lower 1) ∧
    ¬ Injective (lower 1) ∧ Injective (upper 1) ∧ ¬ Surjective (upper 1) := by
  have l := lower_upper 1; obtain ⟨x, hx, he⟩ := first_kernel
  have bad : ¬ Injective (lower 1) := fun inj ↦ hx (inj (he.trans (map_one _).symm))
  exact ⟨l, l.surjective, bad, l.injective, fun h ↦ bad (l.rightInverse_of_surjective h).injective⟩

/-- **The kernels of the successive half-ladder shifts strictly increase and exhaust all loops.**
Each $n$-square truncation kills fewer classes than the next, and their kernels have union
the whole fundamental group. There is no single truncation that kills all loops, although
each fixed loop is killed eventually. The strictness witnesses are lifts of a first-square
class through the right shifts, with change of basepoint on the bottom rail.

Source: Derived here from the graph construction for A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.A, Exercise 5, p. 86. -/
public theorem kernel_exhaustion : StrictMono (fun n : ℕ ↦ (lower n).ker) ∧
    (⋃ n, ((lower n).ker : Set (FundamentalGroup carrier origin))) = univ := by
  refine ⟨strictMono_nat_of_lt_succ (fun n ↦ ?_), eq_univ_of_forall (fun q ↦ ?_)⟩
  · have step (q) : lower (n + 1) q = lower 1 (lower n q) := by rw [add_comm, lower_add]
    apply lt_of_le_of_ne
    · intro q h; change lower (n + 1) q = 1; rw [step, show lower n q = 1 from h, map_one]
    · obtain ⟨q, hn, hq⟩ := first_kernel
      have hmem : upper n q ∈ (lower (n+1)).ker := by
        change lower (n + 1) (upper n q) = 1; rw [step, lower_upper n q, hq]
      intro e; rw [← e] at hmem
      exact hn ((lower_upper n q).symm.trans hmem)
  · obtain ⟨N, h⟩ := eventually_killed q; exact mem_iUnion.mpr ⟨N, h N le_rfl⟩

public theorem literal_maps : ¬ Injective (FundamentalGroup.map (retreat 1) origin) ∧
    ¬ Surjective (FundamentalGroup.map (advance 1) origin) := by
  have same {y : carrier} (h : retreat 1 origin = y) :
      Injective (mapOfEq (retreat 1) h) ↔ Injective (FundamentalGroup.map (retreat 1) origin) := by
    cases h; rw [mapOfEq_rfl]
  obtain ⟨_, _, hL, _, hR⟩ := split_not_invertible
  exact ⟨fun h ↦ hL ((same (retreat_origin 1)).mpr h), fun h ↦
    hR ((fundamentalGroupMulEquivOfPath (returnRail 1)).surjective.comp h)⟩

public theorem split_all (k : ℕ) : LeftInverse (lower k) (upper k) := lower_upper k

public theorem lower_iterate (k : ℕ) : ∀ q : FundamentalGroup carrier origin,
    (lower 1)^[k] q = lower k q := by
  induction k with
  | zero => exact fun q ↦ (lower_zero q).symm
  | succ k ih => intro q; rw [Function.iterate_succ_apply, ih, lower_add]

end HalfLadder
end
