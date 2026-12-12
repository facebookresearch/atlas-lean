/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.InverseLimit
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Tactic

/-! # Paths in the solenoid

For a prime $p$, take the inverse limit of the period-one circles under multiplication by $p$.
All paths have a unique real increment from their initial point, taken along the winding line.
The resulting path components are dense, but the solenoid is not path-connected. The fiber over
zero at the first stage gives representatives: two $p$-adic integers give the same path component
precisely when their difference comes from an ordinary integer. This is a statement about the
set of path components; the winding line is not being identified homeomorphically with a copy of
the usual real line carrying the subspace topology.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
  online edition, §4.3, Proposition 4.67 and its discussion, printed pp. 410–411, for inverse
  towers and their homotopy groups; §3.F, Examples 3F.6–3F.7, printed pp. 313–314, for the
  compatible residues and the algebraic quotient of the p-adic integers by the integers.
  The identification with paths in the circle tower is derived here.
-/

noncomputable section

open Function Set Topology Filter FundamentalGroup
open scoped unitInterval

namespace Solenoid

variable (p : ℕ)

private abbrev bond ⦃i j : ℕ⦄ (_ : i ≤ j) (z : UnitAddCircle) := p ^ (j - i) • z

/-- **The solenoid as an inverse limit of circles.**

For a natural number $p$, take the subgroup of the product of countably many period-one circles
consisting of threads $x=(x_0,x_1,\ldots)$ with $p^{j-i}x_j=x_i$ whenever $i\le j$. Give it the
subspace topology of the product. For $p$ prime this is the $p$-adic solenoid.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §4.3, printed p. 410, defines the inverse limit of a sequence as the
subspace of compatible tuples. The circle tower and additive group model are used here. -/
public def threads : AddSubgroup (ℕ → UnitAddCircle) where
  carrier := InverseLimit.carrier (X := fun _ : ℕ ↦ UnitAddCircle) (bond p)
  zero_mem' := fun _ _ _ ↦ nsmul_zero _
  add_mem' := fun {x y} hx hy i j hij ↦ by
    change _ • (x j + y j) = x i + y i
    exact (nsmul_add ..).trans (congrArg₂ (· + ·) (hx hij) (hy hij))
  neg_mem' := fun {x} hx i j hij ↦ by
    change _ • (-x j) = -x i; exact (smul_neg ..).trans (congrArg Neg.neg (hx hij))

public abbrev Space := ↥(threads p)

public theorem compatible (x : Space p) {i j : ℕ} (h : i ≤ j) :
    p ^ (j - i) • x.val j = x.val i := x.property h

private lemma comp_zero (x : Space p) (n : ℕ) : p ^ n • x.val n = x.val 0 := by
  simpa using compatible p x (Nat.zero_le n)

public instance compactSpace : CompactSpace (Space p) :=
  isCompact_iff_compactSpace.mp (InverseLimit.isCompact_carrier (X := fun _ : ℕ ↦ UnitAddCircle)
    (f := bond p) (by
      intro i j hij; change Continuous fun z : UnitAddCircle ↦ p ^ (j - i) • z; fun_prop))

variable [hp : Fact p.Prime]

private lemma pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
private lemma turn_compat (t : ℝ) {i j : ℕ} (h : i ≤ j) :
    p ^ (j - i) • (↑(t / (p : ℝ) ^ j) : UnitAddCircle) = ↑(t / (p : ℝ) ^ i) := by
  rw [← AddCircle.coe_nsmul]; congr 1; rw [nsmul_eq_mul, Nat.cast_pow]
  rw [show (p : ℝ) ^ j = (p : ℝ) ^ i * (p : ℝ) ^ (j - i) by rw [← pow_add, Nat.add_sub_of_le h]]
  field_simp [(pos p).ne']

/-- **The real winding line in a prime solenoid.**

For a prime $p$, a real number $t$ determines the circle thread with coordinate $n$ equal to
$t/p^n$ modulo one. This gives an additive map from the real line to the solenoid.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §4.3, printed p. 410, gives the compatible-tuple definition of the
inverse limit. The simultaneous real winding map for this circle tower is derived here. -/
public def line : ℝ →+ Space p where
  toFun t := ⟨fun i ↦ ↑(t / (p : ℝ) ^ i), fun _ _ hij ↦ turn_compat p t hij⟩
  map_zero' := Subtype.ext (funext fun i ↦ by simp)
  map_add' a b := Subtype.ext (funext fun i ↦ by simp only [add_div, AddCircle.coe_add]; rfl)

public theorem line_coord (t : ℝ) (n : ℕ) : (line p t).val n = ↑(t / (p : ℝ) ^ n) := by rfl
public theorem continuous_line : Continuous (line p) := by
  apply Continuous.subtype_mk; apply continuous_pi; intro i
  change Continuous fun t : ℝ ↦ (↑(t / (p : ℝ) ^ i) : UnitAddCircle); fun_prop

private lemma line_zero_coord (t : ℝ) : (line p t).val 0 = (t : UnitAddCircle) := by
  rw [line_coord]; simp

public theorem line_injective : Injective (line p) := by
  apply (injective_iff_map_eq_zero _).mpr; intro t ht
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |t| (show (1 : ℝ) < p by exact_mod_cast hp.out.one_lt)
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp
    (congrArg (fun x : Space p ↦ x.val n) ht)
  change m • (1 : ℝ) = t / (p : ℝ) ^ n at hm; rw [zsmul_eq_mul, mul_one] at hm
  have hb : |(m : ℝ)| < 1 := by
    rw [hm, abs_div, abs_of_pos (pow_pos (pos p) n), div_lt_one (pow_pos (pos p) n)]; exact hn
  have hh : (-1 : ℤ) < m ∧ m < 1 := by exact_mod_cast abs_lt.mp hb
  rw [show m = 0 by omega, Int.cast_zero] at hm
  exact (div_eq_zero_iff.mp hm.symm).resolve_right (pow_ne_zero _ (pos p).ne')

private lemma dense_line : DenseRange (line p) := by
  intro x; apply mem_closure_iff_nhds.mpr; intro U hU
  obtain ⟨O, hsub, hO, hxU⟩ := mem_nhds_iff.mp hU
  obtain ⟨V, hV, he⟩ := isOpen_induced_iff.mp hO
  have hxV : x.val ∈ V := (he.symm ▸ hxU : x ∈ Subtype.val ⁻¹' V)
  obtain ⟨F, A, hA, hAV⟩ := isOpen_pi_iff.mp hV x.val hxV
  let N := F.sup id
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (x.val N)
  let t := a * (p : ℝ) ^ N
  have eqN : (line p t).val N = x.val N := by
    change (↑((a * (p : ℝ) ^ N) / (p : ℝ) ^ N) : UnitAddCircle) = _
    rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (pos p).ne')]; exact ha
  refine ⟨line p t, hsub ?_, ⟨t, rfl⟩⟩
  rw [← he]; apply hAV; intro i hi
  have hle : i ≤ N := Finset.le_sup (f := id) hi
  rw [← compatible p (line p t) hle, eqN, compatible p x hle]; exact (hA i hi).2

public instance connectedSpace : ConnectedSpace (Space p) := by
  have := (dense_line p).preconnectedSpace (continuous_line p)
  exact { toNonempty := inferInstance }

private def increment (x : Space p) (c : C(I, Space p)) : C(I, UnitAddCircle) :=
  ⟨fun t ↦ (c t).val 0 - x.val 0,
    ((continuous_apply 0).comp (continuous_subtype_val.comp c.continuous)).sub continuous_const⟩

/-- **Every solenoid path has a unique real winding increment.**

In the inverse limit of circles under multiplication by a prime $p$, fix a continuous path $c$
starting at a thread $x$. There is exactly one continuous real function $v$ on the unit interval
with $v(0)=0$ such that $c(t)_n=x_n+v(t)/p^n$ modulo one for every time $t$ and every stage $n$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.30 and the path-lifting consequence, printed p. 60,
for uniqueness of lifts through each circle covering. The simultaneous real path description is
derived here for the tower of §4.3, p. 410. -/
public theorem path_form (x : Space p) (c : C(I, Space p)) (hs : c 0 = x) :
    ∃! v : C(I, ℝ), v 0 = 0 ∧ ∀ t, c t = x + line p (v t) := by
  let inc := increment p x c
  let h := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hi : inc 0 = (↑(0 : ℝ) : UnitAddCircle) := by
    change (c 0).val 0 - x.val 0 = _; rw [hs, sub_self]; rfl
  let v := h.liftPath inc 0 hi
  have hv₀ : v 0 = 0 := h.liftPath_zero ..
  have ht (t : I) : (v t : UnitAddCircle) = (c t).val 0 - x.val 0 :=
    congrFun (h.liftPath_lifts inc 0 hi) t
  refine ⟨v, ⟨hv₀, fun t ↦ ?_⟩, ?_⟩
  · apply Subtype.ext; funext n
    let A (s : I) := (c s).val n
    let B (s : I) := (x + line p (v s)).val n
    have hA : Continuous A := (continuous_apply n).comp (continuous_subtype_val.comp c.continuous)
    have hB : Continuous B := (continuous_apply n).comp (continuous_subtype_val.comp
      (continuous_const.add ((continuous_line p).comp v.continuous)))
    let hn := (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) (p ^ n)).isCoveringMap
    have eq : (p ^ n • · : UnitAddCircle → UnitAddCircle) ∘ A =
        (p ^ n • · : UnitAddCircle → UnitAddCircle) ∘ B := by
      funext s; change p ^ n • (c s).val n = p ^ n • (x + line p (v s)).val n
      rw [comp_zero, comp_zero]; change _ = x.val 0 + (line p (v s)).val 0
      rw [line_zero_coord, ht]; abel
    have he₀ : A 0 = B 0 := by
      change (c 0).val n = (x + line p (v 0)).val n; rw [hs, hv₀, map_zero, add_zero]
    exact congrFun (hn.eq_of_comp_eq hA hB eq 0 he₀) t
  · rintro w ⟨hw₀, hw⟩; apply DFunLike.coe_injective
    apply h.eq_of_comp_eq w.continuous v.continuous _ 0 (hw₀.trans hv₀.symm)
    funext t; change (w t : UnitAddCircle) = (v t : UnitAddCircle); rw [ht, hw t]
    change _ = (x.val 0 + (line p (w t)).val 0) - x.val 0; rw [line_zero_coord]; abel

/-- **Two solenoid points are joined exactly by a real winding displacement.**

For a prime $p$ let the solenoid consist of compatible points in the tower of circles under
multiplication by $p$. Two threads $x,y$ are joined by a path if and only if there is one real
number $t$ such that $y_n=x_n+t/p^n$ modulo one at every stage $n$. Thus the path components are
cosets of the image of the real winding line.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §4.3, Proposition 4.67, printed pp. 410–411, for inverse towers of
fibrations as background. The path-component criterion for these threads is derived here. -/
public theorem joined_iff (x y : Space p) : Joined x y ↔ ∃ t : ℝ, y = x + line p t := by
  constructor
  · rintro ⟨c⟩; obtain ⟨v, ⟨_, hv⟩, _⟩ := path_form p x c.toContinuousMap c.source
    exact ⟨v 1, c.target.symm.trans (hv 1)⟩
  · rintro ⟨t, rfl⟩
    let f : C(ℝ, Space p) := ⟨fun r ↦ x + line p r, continuous_const.add (continuous_line p)⟩
    have h : Joined (f 0) (f t) := (PathConnectedSpace.joined (0 : ℝ) t).map f.continuous
    simpa [f] using h

/-- **Every path component of a prime solenoid is dense.**

In the subspace topology on the inverse limit of countably many circles under multiplication by a
prime $p$, the path component of each point is dense in the entire solenoid. This is density of
each individual component, not merely of their union.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §4.3, printed p. 410, for the subspace topology on inverse limits.
Density of the path components of this circle tower is derived here. -/
public theorem dense_component (x : Space p) : Dense (pathComponent x) := by
  have heq : pathComponent x = range (fun t : ℝ ↦ x + line p t) := by
    ext y; rw [mem_pathComponent_iff, joined_iff]; exact exists_congr fun _ ↦ eq_comm
  rw [heq]
  exact (Homeomorph.addLeft x).surjective.denseRange.comp (dense_line p)
    (Homeomorph.addLeft x).continuous

/-- **The solenoid has trivial fundamental group at every point.**

For the inverse limit of the period-one circles under multiplication by a prime $p$, every based
loop is nullhomotopic relative to its endpoints. This assertion does not assume that the whole
solenoid is path-connected.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §4.3, Proposition 4.67, printed pp. 410–411, compares the homotopy
groups of a fibration tower with their inverse limits. Example 3F.7, p. 314, computes the zero
inverse limit of the integer multiplication tower. The circle-tower result is proved here using
the actual lifted real path. -/
public theorem pi_one (x : Space p) : Subsingleton (FundamentalGroup (Space p) x) := by
  apply _root_.subsingleton_of_forall_eq 1; intro γ
  obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective γ.asHom
  obtain ⟨v, ⟨h₀, hv⟩, _⟩ := path_form p x c.toContinuousMap c.source
  have h₁ : v 1 = 0 := (line_injective p) (by
    rw [map_zero]; exact add_left_cancel (((hv 1).symm.trans c.target).trans (add_zero x).symm))
  let d : Path (0 : ℝ) 0 := ⟨v, h₀, h₁⟩
  let f : C(ℝ, Space p) := ⟨fun t ↦ x + line p t, continuous_const.add (continuous_line p)⟩
  have hx : f 0 = x := by simp [f]
  have eq : (mapOfEq f hx) (fromPath (.mk d)) = γ := by
    apply CategoryTheory.End.ext; rw [mapOfEq_apply, ← hc, ← Path.Homotopic.Quotient.mk_map]
    apply congrArg Path.Homotopic.Quotient.mk; apply Path.ext; funext t; exact (hv t).symm
  rw [← eq, Subsingleton.elim (fromPath (.mk d)) 1, map_one]

private lemma ratio (n : ℕ) (k : ℤ) :
    ZMod.toAddCircle (k : ZMod (p ^ n)) = (line p k).val n := by
  rw [ZMod.toAddCircle_intCast, line_coord, Nat.cast_pow]

private lemma compat_res (i j : ℕ) (h : i ≤ j) (a : ℤ_[p]) :
    p ^ (j - i) • ZMod.toAddCircle (a.toZModPow j) = ZMod.toAddCircle (a.toZModPow i) := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (a.toZModPow j)
  have hi := PadicInt.cast_toZModPow i j h a
  rw [← hk, ZMod.cast_intCast (pow_dvd_pow p h)] at hi
  rw [← hk, ← hi, ratio, ratio]; exact compatible p (line p k) h

/-- **A p-adic integer defines a solenoid point in the first projection fiber.**

For a prime $p$, a $p$-adic integer $a$ gives a thread over zero in the first circle. Coordinate
$n$ is the residue of $a$ modulo $p^n$, divided by $p^n$ in the period-one circle. This gives an
additive map into the solenoid.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.F, Example 3F.6, printed pp. 313–314, identifies the p-adic integers
with compatible residues. The residue map to the zero fiber of the circle tower is derived here.
-/
public def vertical : ℤ_[p] →+ Space p where
  toFun a := ⟨fun n ↦ ZMod.toAddCircle (a.toZModPow n), fun i j h ↦ compat_res p i j h a⟩
  map_zero' := Subtype.ext (funext fun n ↦ by
    change ZMod.toAddCircle ((PadicInt.toZModPow n) 0) = 0; simp)
  map_add' a b := Subtype.ext (funext fun n ↦ by
    change ZMod.toAddCircle ((PadicInt.toZModPow n) (a + b)) = _; rw [map_add, map_add]; rfl)

public theorem vertical_coord (a : ℤ_[p]) (n : ℕ) :
    (vertical p a).val n = ZMod.toAddCircle (a.toZModPow n) := by rfl

private lemma vertical_injective : Injective (vertical p) := by
  intro a b h; apply PadicInt.ext_of_toZModPow.mp; intro n
  exact ZMod.toAddCircle_injective _ (congrArg (fun z : Space p ↦ z.val n) h)

public theorem vertical_int (k : ℤ) : vertical p (k : ℤ_[p]) = line p (k : ℝ) := by
  apply Subtype.ext; funext n; rw [vertical_coord, map_intCast, ratio]

private lemma vertical_zero_coord (a : ℤ_[p]) : (vertical p a).val 0 = 0 := by
  rw [vertical_coord]; apply ZMod.toAddCircle_eq_zero.mpr
  have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
  exact Subsingleton.elim ..

private lemma exists_residue (x : Space p) (hx : x.val 0 = 0) : ∃ a : ℤ_[p], vertical p a = x := by
  have h (n : ℕ) : ∃ k : ℤ, (line p (k : ℝ)).val n = x.val n := by
    obtain ⟨m, _, hm⟩ := (AddCircle.nsmul_eq_zero_iff (pow_pos hp.out.pos n)).mp
      ((comp_zero p x n).trans hx)
    refine ⟨m, ?_⟩; rw [line_coord]; simpa only [Int.cast_natCast, Nat.cast_pow, mul_one] using hm
  choose k hk using h
  have hd (n : ℕ) : (p : ℤ) ^ n ∣ k (n + 1) - k n := by
    rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub]; apply ZMod.toAddCircle_injective _
    rw [ratio, ratio, hk, ← compatible p (line p (k (n + 1))) (Nat.le_succ n), hk,
      compatible p x (Nat.le_succ n)]
  let a := PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub k p hd)
  refine ⟨a, Subtype.ext (funext fun n ↦ ?_)⟩; rw [vertical_coord]
  rw [show a.toZModPow n = (k n : ZMod (p ^ n)) from
    PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub k p hd n, ratio, hk]

/-- **Compatible p-adic residues parameterize precisely the zero fiber of the solenoid.**

In the inverse limit of the circles under multiplication by a prime $p$, a thread has zeroth
coordinate zero if and only if it comes from a unique $p$-adic integer. The residue modulo $p^n$
specifies the numerator of its $n$th circle coordinate with denominator $p^n$. This is a
parameterization of the fiber as a set.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.F, Example 3F.6, printed pp. 313–314, for compatible residues in the
p-adic integers. The application to the fiber of the solenoid is derived here. -/
public theorem zero_fiber (x : Space p) : x.val 0 = 0 ↔ ∃! a : ℤ_[p], vertical p a = x := by
  constructor
  · intro hx; obtain ⟨a, ha⟩ := exists_residue p x hx
    exact ⟨a, ha, fun b hb ↦ vertical_injective p (hb.trans ha.symm)⟩
  · rintro ⟨a, rfl, _⟩; exact vertical_zero_coord p a

public abbrev integers : AddSubgroup ℤ_[p] := (Int.castAddHom ℤ_[p]).range

public theorem vertical_joined_iff (a b : ℤ_[p]) :
    Joined (vertical p a) (vertical p b) ↔ b - a ∈ integers p := by
  rw [joined_iff]; constructor
  · rintro ⟨t, ht⟩
    have e : vertical p (b - a) = line p t := by rw [map_sub, ht]; abel
    have v := congrArg (fun z : Space p ↦ z.val 0) e; rw [vertical_zero_coord, line_zero_coord] at v
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp v.symm
    rw [zsmul_eq_mul, mul_one] at hk
    exact ⟨k, vertical_injective p ((vertical_int p k).trans ((congrArg (line p) hk).trans e.symm))⟩
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [← vertical_int, ← map_add]; apply congrArg (vertical p)
    change (k : ℤ_[p]) = b - a at hk; rw [hk]; abel

private lemma repr (x : Space p) : ∃ a : ℤ_[p], Joined (vertical p a) x := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (x.val 0)
  have hh : (x - line p t).val 0 = 0 := by
    change x.val 0 - (line p t).val 0 = 0; rw [line_zero_coord, ht, sub_self]
  obtain ⟨a, ha⟩ := exists_residue p _ hh
  exact ⟨a, (joined_iff ..).mpr ⟨t, by rw [ha, sub_add_cancel]⟩⟩

/-- **The path components of the prime solenoid are indexed by p-adic integers modulo integers.**

For a prime $p$, let $S$ be the inverse limit of the circle tower with bonding map multiplication
by $p$. Sending $a\in\mathbb Z_p$ to the path component of its residue thread induces a bijection
$\mathbb Z_p/\mathbb Z\to\pi_0(S)$, where $\mathbb Z$ is the additive image of the ordinary
integers. This classifies path components, not connected components, and asserts a bijection of
sets rather than a homeomorphism.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.F, Examples 3F.6–3F.7, printed pp. 313–314, for the compatible
residues and the algebraic derived-limit quotient. See §4.3 after Proposition 4.67, p. 411, for
the positive-degree tower comparison. The geometric identification with the path components is
derived here. -/
public def components : (ℤ_[p] ⧸ integers p) ≃ ZerothHomotopy (Space p) := by
  let f : ℤ_[p] ⧸ integers p → ZerothHomotopy (Space p) :=
    Quotient.lift (fun a ↦ ZerothHomotopy.mk (vertical p a)) (by
      intro a b h; apply Quotient.sound; apply (vertical_joined_iff p a b).mpr
      simpa only [sub_eq_neg_add] using (QuotientAddGroup.leftRel_apply.mp h))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨a⟩ ⟨b⟩ hab; apply Quotient.sound; apply QuotientAddGroup.leftRel_apply.mpr
    simpa only [sub_eq_neg_add] using (vertical_joined_iff p a b).mp (Quotient.exact
      (show ZerothHomotopy.mk (vertical p a) = ZerothHomotopy.mk (vertical p b) from hab))
  · rintro ⟨x⟩; obtain ⟨a, ha⟩ := repr p x; exact ⟨QuotientAddGroup.mk a, Quotient.sound ha⟩

public theorem components_mk (a : ℤ_[p]) : components p (QuotientAddGroup.mk a) =
    ZerothHomotopy.mk (vertical p a) := by rfl

private lemma exists_fraction : ∃ a : ℤ_[p], ((p : ℤ_[p]) + 1) * a = 1 ∧ a ∉ integers p := by
  have hn : ¬ IsUnit (-(p : ℤ_[p])) := PadicInt.not_isUnit_iff.mpr (by
    rw [norm_neg, PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
  have hu := (IsLocalRing.isUnit_or_isUnit_one_sub_self (-(p : ℤ_[p]))).resolve_left hn
  rw [sub_neg_eq_add, add_comm] at hu; obtain ⟨u, hu⟩ := hu
  have he : ((p : ℤ_[p]) + 1) * (↑u⁻¹ : ℤ_[p]) = 1 := by rw [← hu, Units.mul_inv]
  refine ⟨↑u⁻¹, he, ?_⟩; rintro ⟨m, hm⟩; change (m : ℤ_[p]) = ↑u⁻¹ at hm
  rw [← hm] at he; have hh : ((p : ℤ) + 1) * m = 1 := by exact_mod_cast he
  have hd : ((p : ℤ) + 1) ∣ 1 := ⟨m, hh.symm⟩
  have hpos : 1 < (p : ℤ) := by exact_mod_cast hp.out.one_lt
  have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hd; omega

/-- **A prime solenoid is not path-connected.**

For every prime $p$, the inverse limit of circles under multiplication by $p$ has points which
cannot be joined by a path. This distinguishes its path components from its one connected
component.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.F, Example 3F.6, printed pp. 313–314, for p-adic integers and the
ordinary integer subgroup; §4.3, p. 410, for the inverse limit model. The failure of path
connectivity in this solenoid is derived here. -/
public theorem not_pathConnected : ¬ PathConnectedSpace (Space p) := by
  intro h; obtain ⟨a, _, ha⟩ := exists_fraction p
  have hj := PathConnectedSpace.joined (vertical p 0) (vertical p a)
  exact ha (by simpa only [sub_zero] using (vertical_joined_iff p 0 a).mp hj)

end Solenoid
