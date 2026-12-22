/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
public import MathlibExt.Topology.Covering.DeckTransformations
public import MathlibExt.Topology.Covering.Lemmas
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic

/-! # Discriminant winding for distinct planar points

The Vandermonde changes sign under odd relabeling. Its square therefore has a well-defined
integer winding on loops of unordered distinct complex points. We identify its square-root
cover, compute a half twist and a full rotation, and determine the simultaneous image of winding
and endpoint permutation without identifying the configuration fundamental group with an abstract
presented group. The logarithm-lift convention makes a counterclockwise turn positive.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
  online edition, §1.1, Theorem 1.7, pp. 29–30 and §4.K, Example 4K.4, p. 481. These supply
  background on winding and unordered roots, not the discriminant calculation.
-/

public section

noncomputable section

open Complex Function Set Topology Matrix Equiv FundamentalGroup

namespace RootWinding

variable {n : ℕ}

local notation "square" => (fun q : ℂˣ ↦ q ^ 2)

abbrev Ordered (n : ℕ) :=
  { u : Fin n → ℂ // Injective u }

scoped instance reorder (n : ℕ) : MulAction (Perm (Fin n)) (Ordered n) where
  smul s u := ⟨u.val ∘ s.symm, u.property.comp s.symm.injective⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private instance reCont : ContinuousConstSMul (Perm (Fin n)) (Ordered n) :=
  ⟨fun s ↦ by
    apply Continuous.subtype_mk
    exact continuous_pi fun i ↦ (continuous_apply (s.symm i)).comp continuous_subtype_val⟩

private instance reFree : IsCancelSMul (Perm (Fin n)) (Ordered n) :=
  ⟨fun _s _t u eq ↦
    congrArg Equiv.symm
      (Equiv.ext fun i ↦ u.property (congrArg (fun v : Ordered n ↦ v.val i) eq))⟩

private lemma ordOpen (n : ℕ) : IsOpen {u : Fin n → ℂ | Injective u} := by
  have e : {u : Fin n → ℂ | Injective u} = ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {u | u i ≠ u j} := by
    ext u; simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h i j ↦ h.ne, fun h i j eq ↦ by_contra fun ne ↦ h i j ne eq⟩
  rw [e]
  exact
    isOpen_iInter_of_finite fun i ↦
      isOpen_iInter_of_finite fun j ↦
        isOpen_iInter_of_finite fun _ ↦
          isOpen_ne_fun (continuous_apply i) (continuous_apply j)

private instance ordLC : LocallyCompactSpace (Ordered n) :=
  (ordOpen n).locallyCompactSpace

abbrev Base (n : ℕ) :=
  MulAction.orbitRel.Quotient (Perm (Fin n)) (Ordered n)

abbrev forget (u : Ordered n) : Base n :=
  Quotient.mk _ u

theorem ordering_cover : IsQuotientCoveringMap (forget (n := n)) (Perm (Fin n)) :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-! ## Descending the Vandermonde determinant -/

private abbrev detV (u : Fin n → ℂ) :=
  (Matrix.vandermonde u).det

private lemma det_ne (u : Ordered n) : detV u.val ≠ 0 :=
  Matrix.det_vandermonde_ne_zero_iff.mpr u.property

private lemma det_cont : Continuous (fun u : Ordered n ↦ detV u.val) := by
  simp only [detV, Matrix.det_vandermonde]
  exact
    continuous_finsetProd _ fun i _ ↦
      continuous_finsetProd _ fun j _ ↦
        ((continuous_apply j).comp continuous_subtype_val).sub
          ((continuous_apply i).comp continuous_subtype_val)

def vandermondeUnit : C(Ordered n, ℂˣ) :=
  ⟨fun u ↦ Units.mk0 _ (det_ne u),
    Units.continuous_iff.mpr ⟨det_cont, det_cont.inv₀ det_ne⟩⟩

private abbrev signUnit (s : Perm (Fin n)) : ℂˣ :=
  Units.map (Int.castRingHom ℂ).toMonoidHom (Perm.sign s)

lemma vandermonde_relabel (s : Perm (Fin n)) (u : Ordered n) :
    vandermondeUnit (s • u) =
      Units.map (Int.castRingHom ℂ).toMonoidHom (Perm.sign s) * vandermondeUnit u :=
  by
  apply Units.ext
  change
    ((Matrix.vandermonde u.val).submatrix s.symm id).det =
      ((Perm.sign s : ℤˣ) : ℤ) * detV u.val
  rw [Matrix.det_permute]; simp

/-- **The squared Vandermonde is a nonzero discriminant on unordered planar configurations.**

Let $B_n$ be the quotient of injective complex $n$-tuples by permutation of the labels, with
its quotient topology. The function $\Delta:B_n\to\mathbb C^\times$ has value
$\prod_{i<j}(z_j-z_i)^2$ in any ordering. It is continuous and independent of the ordering,
including the empty-product cases $n=0,1$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.1, Theorem 1.7, pp. 29–30 (positive winding generator), and §4.K,
Example 4K.4, p. 481 (unordered root coordinates), as background. The discriminant on the
distinct-point locus is constructed here. -/
def discriminant : C(Base n, ℂˣ) where
  toFun :=
    Quotient.lift (fun u ↦ vandermondeUnit u ^ 2)
      (fun u v ⟨g, h⟩ ↦ by
        rw [← h, vandermonde_relabel, mul_pow]
        change (signUnit g) ^ 2 * (vandermondeUnit v) ^ 2 = (vandermondeUnit v) ^ 2
        rw [signUnit, ← map_pow, Int.units_sq, map_one, one_mul])
  continuous_toFun :=
    ordering_cover.toIsQuotientMap.continuous_iff.mpr (vandermondeUnit.continuous.pow 2)

lemma disc_forget (u : Ordered n) : discriminant (forget u) = vandermondeUnit u ^ 2 := by
  rfl

/-! ## The alternating quotient and the square-root pullback -/

abbrev Orientation (n : ℕ) :=
  MulAction.orbitRel.Quotient (alternatingGroup (Fin n)) (Ordered n)

abbrev oriented (u : Ordered n) : Orientation n :=
  Quotient.mk _ u

private instance altCont : ContinuousConstSMul (alternatingGroup (Fin n)) (Ordered n) :=
  ⟨fun g ↦ continuous_const_smul g.val⟩

private instance altFree : IsCancelSMul (alternatingGroup (Fin n)) (Ordered n) :=
  ⟨fun g h u e ↦ Subtype.ext (IsCancelSMul.right_cancel' g.val h.val u e)⟩

private lemma altCover :
    IsQuotientCoveringMap (oriented (n := n)) (alternatingGroup (Fin n)) :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

private lemma alt_sign_iff (g : Perm (Fin n)) :
    signUnit g = 1 ↔ g ∈ alternatingGroup (Fin n) := by
  change _ ↔ Perm.sign g = 1
  rcases Int.units_eq_one_or (Perm.sign g) with h | h <;> simp [signUnit, h]

private def send (u : Ordered n) : Function.Pullback (discriminant (n := n)) square :=
  ⟨(forget u, vandermondeUnit u), disc_forget u⟩

def rootMap : C(Orientation n, Function.Pullback (discriminant (n := n)) square) where
  toFun :=
    Quotient.lift send
      (fun u v ⟨g, h⟩ ↦ by
        change g.val • v = u at h; subst u; apply Subtype.ext
        apply Prod.ext (ordering_cover.map_smul g.val)
        change vandermondeUnit (g.val • v) = vandermondeUnit v
        rw [vandermonde_relabel, show Perm.sign g.val = 1 from g.property, map_one, one_mul])
  continuous_toFun :=
    altCover.toIsQuotientMap.continuous_iff.mpr
      ((ordering_cover.continuous.prodMk vandermondeUnit.continuous).subtype_mk _)

lemma rootMap_oriented (u : Ordered n) :
    (rootMap (oriented u)).val = (forget u, vandermondeUnit u) := by rfl

private lemma root_inj : Injective (rootMap (n := n)) := by
  rintro ⟨u⟩ ⟨v⟩ h; have base : forget u = forget v := congrArg Function.Pullback.fst h
  obtain ⟨g, he⟩ := ordering_cover.apply_eq_iff_mem_orbit.mp base
  have val : vandermondeUnit u = vandermondeUnit v := congrArg Function.Pullback.snd h
  rw [← he, vandermonde_relabel] at val
  exact Quotient.sound ⟨⟨g, (alt_sign_iff _).mp (mul_eq_right.mp val)⟩, he⟩

private lemma root_surj [Nontrivial (Fin n)] : Surjective (rootMap (n := n)) := by
  rintro ⟨⟨b, q⟩, hq⟩; obtain ⟨u, rfl⟩ := ordering_cover.surjective b
  change vandermondeUnit u ^ 2 = q ^ 2 at hq; have hv := congrArg Units.val hq
  change (↑(vandermondeUnit u) : ℂ) ^ 2 = (q : ℂ) ^ 2 at hv
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with h | h
  · exact ⟨oriented u, Subtype.ext (Prod.ext rfl (Units.ext h))⟩
  · obtain ⟨g, hg⟩ := Perm.sign_surjective (Fin n) (-1)
    refine ⟨oriented (g • u), Subtype.ext (Prod.ext (ordering_cover.map_smul g) ?_)⟩
    change vandermondeUnit (g • u) = q; rw [vandermonde_relabel]; apply Units.ext
    change (↑((Perm.sign g : ℤˣ) : ℤ) : ℂ) * (vandermondeUnit u : ℂ) = _; rw [hg, h]; simp

private lemma square_cov : IsCoveringMap square :=
  (Complex.isQuotientCoveringMap_npow 2).isCoveringMap

private def graphIso : { z : Base n × ℂˣ // discriminant z.1 = z.2 } ≃ₜ Base n where
  toFun z := z.val.1
  invFun b := ⟨(b, discriminant b), rfl⟩
  left_inv z := Subtype.ext (Prod.ext rfl z.property)
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk discriminant.continuous).subtype_mk _

theorem root_covering :
    IsCoveringMap (Function.Pullback.fst (f := discriminant (n := n)) (g := square)) := by
  let graph : Set (Base n × ℂˣ) := {z | discriminant z.1 = z.2}
  exact
    (((Homeomorph.refl (Base n)).isCoveringMap.prodMap square_cov).restrictPreimage
          graph).homeomorph_comp
      graphIso

private lemma local_root : IsLocalHomeomorph (rootMap (n := n)) := by
  apply
    IsLocalHomeomorph.of_comp (g := Function.Pullback.fst) _ root_covering.isLocalHomeomorph
      rootMap.continuous
  have e : IsLocalHomeomorph ((Function.Pullback.fst ∘ rootMap) ∘ oriented (n := n)) :=
    ordering_cover.isCoveringMap.isLocalHomeomorph
  have h :=
    e.isLocalHomeomorphOn (s := univ) |>.of_comp_right
      altCover.isCoveringMap.isLocalHomeomorph.isLocalHomeomorphOn
  rw [image_univ, altCover.surjective.range_eq] at h
  exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr h

/-- **An ordering up to even permutation chooses a square root of the discriminant.**

For $n\ge2$, let $B_n$ be the space of unordered configurations of $n$ distinct complex
points, and let $Y_n$ be the quotient of injective complex $n$-tuples by even permutations.
There is a homeomorphism over $B_n$ from $Y_n$ to the pullback of $q\mapsto q^2$ on $\mathbb
C^\times$ along the squared Vandermonde $\Delta$. An ordering $(z_i)$ gives the root
$\prod_{i<j}(z_j-z_i)$. The two roots correspond to the two parity classes of orderings.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.1, Theorem 1.7, pp. 29–30 (positive winding generator), and §4.K,
Example 4K.4, p. 481 (unordered root coordinates), as background. The alternating-quotient
homeomorphism is derived here. -/
def rootHomeomorph [Nontrivial (Fin n)] :
    Orientation n ≃ₜ Function.Pullback (discriminant (n := n)) square :=
  local_root.toHomeomorphOfBijective ⟨root_inj, root_surj⟩

/-! ## The signed integer from the complex exponential cover -/

private abbrev nz :=
  { z : ℂ // z ≠ 0 }

private abbrev expMap (z : ℂ) : nz :=
  ⟨z.exp, z.exp_ne_zero⟩

private abbrev period : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I

private lemma period_ne : period ≠ 0 := by
  unfold period
  exact
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero

private def nzDisc : C(Base n, nz) :=
  ⟨(unitsHomeomorphNeZero (G₀ := ℂ)) ∘ discriminant,
    unitsHomeomorphNeZero.continuous.comp discriminant.continuous⟩

private abbrev logPoint (z : nz) : expMap ⁻¹' { z } :=
  ⟨z.val.log, Subtype.ext (Complex.exp_log z.property)⟩

private def logEquiv (z : nz) : FundamentalGroup nz z ≃* Multiplicative ℤ :=
  (Complex.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv (logPoint z)).trans
    (MulOpposite.opMulEquiv.symm.trans
      (AddSubgroup.zmultiplesEquivInt period_ne).toMultiplicative)

def winding (b : Base n) : FundamentalGroup (Base n) b →* Multiplicative ℤ :=
  (logEquiv (nzDisc b)).toMonoidHom.comp (FundamentalGroup.map nzDisc b)

private lemma winding_calc {b : Base n} (c : Path b b) (L : C(unitInterval, ℂ))
    (h : ∀ t, (L t).exp = (discriminant (c t) : ℂ)) (w : ℤ) (hw : L 1 = w * period + L 0) :
    (winding b (.of (.mk c))).toAdd = w := by
  let x := nzDisc b
  let e : expMap ⁻¹' { x } :=
    ⟨L 0,
      Subtype.ext ((h 0).trans (congrArg (fun b : Base n ↦ (discriminant b : ℂ)) c.source))⟩
  let p := c.map (nzDisc (n := n)).continuous
  let k : AddSubgroup.zmultiples period :=
    ⟨w • period, AddSubgroup.zsmul_mem_zmultiples _ _⟩
  have lift : expMap ∘ L = p := funext fun t ↦ Subtype.ext (h t)
  have motion : L 1 = Multiplicative.ofAdd k • e.val := by
    change L 1 = w • period + L 0
    simpa only [zsmul_eq_mul] using hw
  have he :=
    Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_apply_mk_eq (e := e)
      lift rfl motion
  change
    (AddSubgroup.zmultiplesEquivInt period_ne)
        ((Complex.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv (logPoint x)
            (.of (.mk p))).unop.toAdd) =
      w
  rw [Complex.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv_eq (logPoint x) e]
  change
    (AddSubgroup.zmultiplesEquivInt period_ne)
        ((Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite e
            (.of (.mk p))).unop.toAdd) =
      w
  rw [he]; exact AddSubgroup.zmultiplesEquivInt_apply_zsmul period_ne w

abbrev atOrder (u : Ordered n) : forget ⁻¹' {forget u} :=
  ⟨u, rfl⟩

def permutation (u : Ordered n) : FundamentalGroup (Base n) (forget u) →* Perm (Fin n) :=
  (MulEquiv.inv' (Perm (Fin n))).symm.toMonoidHom.comp
    (ordering_cover.fundamentalGroupToMulOpposite (atOrder u))

private lemma endpoint (u : Ordered n) (g : FundamentalGroup (Base n) (forget u)) :
    (permutation u g)⁻¹ • u =
      (ordering_cover.isCoveringMap.monodromy g.asHom (atOrder u)).val :=
  by
  change ((ordering_cover.fundamentalGroupToMulOpposite (atOrder u) g).unop⁻¹)⁻¹ • u = _
  rw [inv_inv]
  exact ordering_cover.unop_fundamentalGroupToMulOpposite_smul (e := atOrder u) (γ := g)

lemma endpoint_label (u : Ordered n) (g : FundamentalGroup (Base n) (forget u))
    (i : Fin n) :
    (ordering_cover.isCoveringMap.monodromy g.asHom (atOrder u)).val.val i =
      u.val (permutation u g i) :=
  by rw [← endpoint]; rfl

private lemma sign_coe (s : Perm (Fin n)) : (signUnit s : ℂ) = ((Perm.sign s : ℤˣ) : ℤ) := by rfl

/-- **Discriminant winding detects the sign of the endpoint permutation of the roots.**

Choose an ordering of $n$ distinct complex points. Lift a loop of unordered configurations
starting there and follow each initial label to its endpoint. If the resulting permutation is
$\sigma$ and the winding of the squared Vandermonde about zero is $w$, then
$\operatorname{sgn}(\sigma)=(-1)^w$. Winding is positive for a counterclockwise turn, and the
formula is independent of how the other labels are named.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.1, Theorem 1.7, pp. 29–30 (positive winding generator), and §4.K,
Example 4K.4, p. 481 (unordered root coordinates), as background. The parity formula for the
discriminant is derived here. -/
theorem parity (u : Ordered n) (g : FundamentalGroup (Base n) (forget u)) :
    Perm.sign (permutation u g) = (-1 : ℤˣ) ^ (winding (forget u) g).toAdd := by
  obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
  obtain rfl : g = .of (.mk c) := CategoryTheory.End.ext hc.symm
  let a := ordering_cover.isCoveringMap.liftPath c.toContinuousMap u c.source
  have fa (t : unitInterval) : forget (a t) = c t :=
    congrFun (ordering_cover.isCoveringMap.liftPath_lifts ..) t
  have ha : a 0 = u := ordering_cover.isCoveringMap.liftPath_zero ..
  let v : C(unitInterval, nz) :=
    ⟨fun t ↦ ⟨(vandermondeUnit (a t) : ℂ), Units.ne_zero _⟩,
      (Units.continuous_val.comp (vandermondeUnit.continuous.comp a.continuous)).subtype_mk
        _⟩
  let L :=
    Complex.isCoveringMap_exp.liftPath v (logPoint (v 0)).val (logPoint (v 0)).property.symm
  have hv (t : unitInterval) : (L t).exp = (vandermondeUnit (a t) : ℂ) :=
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftPath_lifts ..) t)
  let D : C(unitInterval, ℂ) := ⟨fun t ↦ 2 * L t, continuous_const.mul L.continuous⟩
  have hD (t : unitInterval) : (D t).exp = (discriminant (c t) : ℂ) := by
    change (2 * L t).exp = _; rw [← fa, disc_forget, two_mul, Complex.exp_add, hv]
    simp [pow_two]
  obtain ⟨w, hw⟩ :=
    Complex.exp_eq_exp_iff_exists_int.mp ((hD 1).trans (by rw [c.target, ← c.source, hD]))
  have hW := winding_calc c D hD w (by rw [hw]; ring)
  have d : L 1 = L 0 + (w : ℂ) * (Real.pi * I) := by
    change 2 * L 1 = 2 * L 0 + _ at hw
    linear_combination hw / 2
  have turn : (L 1).exp = (L 0).exp * (-1 : ℂ) ^ w := by
    rw [d, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  let σ := permutation u (.of (.mk c))
  have a1 : a 1 = σ⁻¹ • u := (endpoint u (.of (.mk c))).symm
  rw [hv, hv, ha, a1, vandermonde_relabel, Units.val_mul, sign_coe, Perm.sign_inv] at turn
  have eq : (((Perm.sign σ : ℤˣ) : ℤ) : ℂ) = (-1 : ℂ) ^ w := by
    apply mul_right_cancel₀ (Units.ne_zero (vandermondeUnit u)); simpa [mul_comm] using turn
  rw [hW]; change Perm.sign σ = (-1 : ℤˣ) ^ w
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> rw [h] at eq ⊢ <;>
        simp only [neg_one_zpow_eq_ite] at eq ⊢ <;>
      split_ifs at * <;>
    norm_num at *

/-! ## Rotating one pair with the remaining points fixed -/

private lemma det_cons (a : ℂ) (v : Fin n → ℂ) :
    detV (Fin.cons a v) = (∏ i, (v i - a)) * detV v := by
  simp only [detV, Matrix.det_vandermonde, Fin.prod_univ_succ, Fin.prod_Ioi_zero,
    Fin.prod_Ioi_succ, Fin.cons_zero, Fin.cons_succ]

private def far (k : ℕ) (i : Fin k) : ℂ :=
  ((i.val : ℂ) + 3)

private lemma far_inj (k : ℕ) : Injective (far k) := fun _ _ e ↦
  Fin.ext (Nat.cast_injective (R := ℂ) (add_right_cancel e))

private lemma far_norm (i : Fin n) : 1 < ‖far n i‖ := by
  change 1 < ‖(i.val : ℂ) + 3‖
  norm_cast; omega

private def phase (t : unitInterval) :=
  ((t.val : ℂ) * Real.pi * I).exp

private lemma phase_one (t : unitInterval) : ‖phase t‖ = 1 := by
  simp [phase, Complex.norm_exp]

private lemma phase0 : phase 0 = 1 := by simp [phase]

private lemma phase1 : phase 1 = -1 := by simp [phase, Complex.exp_pi_mul_I]

def moving (k : ℕ) (t : unitInterval) : Ordered (k + 2) :=
  ⟨Fin.cons (-(phase t)) (Fin.cons (phase t) (far k)),
    by
    apply Fin.cons_injective_of_injective
    · rintro ⟨i, hi⟩
      induction i using Fin.cases with
      | zero =>
        change phase t = -phase t at hi
        exact (Complex.exp_ne_zero _) (by change phase t = 0; linear_combination hi / 2)
      | succ i =>
        change far k i = -phase t at hi; have h := far_norm i
        rw [hi, norm_neg, phase_one] at h; exact lt_irrefl _ h
    · apply Fin.cons_injective_of_injective _ (far_inj k); rintro ⟨i, h⟩
      exact (far_norm i).ne' ((congrArg norm h).trans (phase_one t))⟩

private lemma moving_cont (k : ℕ) : Continuous (moving k) := by
  apply Continuous.subtype_mk
  apply continuous_pi; intro i
  induction i using Fin.cases with
  | zero => change Continuous fun t : unitInterval ↦ -phase t; unfold phase; fun_prop
  | succ i =>
    induction i using Fin.cases with
    | zero => change Continuous phase; unfold phase; fun_prop
    | succ j => exact continuous_const

private abbrev swap01 (k : ℕ) :=
  Equiv.swap (0 : Fin (k + 2)) (Fin.succ (0 : Fin (k + 1)))

private lemma swap_ne (k : ℕ) : (0 : Fin (k + 2)) ≠ (Fin.succ (0 : Fin (k + 1))) :=
  (Fin.succ_ne_zero _).symm

private lemma swap_end (k : ℕ) : moving k 1 = swap01 k • moving k 0 := by
  apply Subtype.ext; funext i
  change (moving k 1).val i = (moving k 0).val ((swap01 k).symm i)
  unfold swap01; rw [Equiv.symm_swap]
  induction i using Fin.cases with
  | zero =>
    rw [Equiv.swap_apply_left]; change -phase 1 = phase 0
    rw [phase1, phase0, neg_neg]
  | succ i =>
    induction i using Fin.cases with
    | zero => rw [Equiv.swap_apply_right]; change phase 1 = -phase 0; rw [phase1, phase0]
    | succ j =>
      rw [Equiv.swap_apply_of_ne_of_ne (by exact Fin.succ_ne_zero _)
          (fun h ↦ Fin.succ_ne_zero j (Fin.succ_injective _ h))]
      rfl

def halfTwist (k : ℕ) : Path (forget (moving k 0)) (forget (moving k 0)) :=
  ⟨⟨fun t ↦ forget (moving k t), ordering_cover.continuous.comp (moving_cont _)⟩, rfl,
    (congrArg forget (swap_end k)).trans (ordering_cover.map_smul _)⟩

abbrev halfClass (k : ℕ) : FundamentalGroup _ (forget (moving k 0)) :=
  .of (.mk (halfTwist k))

lemma half_permutation (k : ℕ) :
    permutation (moving k 0) (halfClass k) =
      Equiv.swap (0 : Fin (k + 2)) (Fin.succ (0 : Fin (k + 1))) := by
  have e := endpoint (moving k 0) (halfClass k)
  rw [ordering_cover.isCoveringMap.monodromy_eq_apply_one (Γ := ⟨moving k, moving_cont _⟩)
      rfl rfl] at e
  change _ = moving k 1 at e; rw [swap_end] at e
  have h := IsCancelSMul.right_cancel' _ _ _ e
  exact inv_injective (h.trans (Equiv.symm_swap ..).symm)

private def crossTerm (i : Fin n) (t : unitInterval) :=
  far n i ^ 2 - phase t ^ 2

private lemma det_half (k : ℕ) (t : unitInterval) :
    detV (moving k t).val = 2 * phase t * (∏ i : Fin k, crossTerm i t) * detV (far k) := by
  change detV (Fin.cons _ (Fin.cons _ (far k))) = _
  rw [det_cons, det_cons, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, sub_neg_eq_add]
  unfold crossTerm
  have eq :
    ∀ i : Fin k, far k i ^ 2 - phase t ^ 2 = (far k i + phase t) * (far k i - phase t) :=
    fun i ↦ by ring
  simp_rw [eq]; rw [Finset.prod_mul_distrib]; ring

private lemma cross_pos (i : Fin n) (t : unitInterval) : 0 < (crossTerm i t).re := by
  have h := Complex.re_le_norm (phase t ^ 2); rw [norm_pow, phase_one, one_pow] at h
  have hx : (far n i ^ 2).re = ((i.val : ℝ) + 3) ^ 2 := by
    simp [far, pow_two, Complex.mul_re]
  rw [crossTerm, Complex.sub_re, hx]; nlinarith [Nat.cast_nonneg (α := ℝ) i.val]

private def halfLog (k : ℕ) : C(unitInterval, ℂ) :=
  ⟨fun t ↦
    2 *
      (Complex.log (2 * detV (far k)) + (t.val : ℂ) * Real.pi * I +
        ∑ i : Fin k, (crossTerm i t).log),
    by
    apply continuous_const.mul; apply Continuous.add
    · fun_prop
    · apply continuous_finsetSum; intro i _; apply continuous_iff_continuousAt.mpr; intro t
      apply
        (continuousAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inl (cross_pos i t)))).comp
      unfold crossTerm phase; fun_prop⟩

private lemma log_half (k : ℕ) (t : unitInterval) :
    ((halfLog k) t).exp = (discriminant (halfTwist k t) : ℂ) := by
  change ((2 : ℂ) * _).exp = (↑(discriminant (forget (moving k t))) : ℂ); rw [disc_forget]
  change _ = (detV (moving k t).val) ^ 2
  rw [two_mul, Complex.exp_add, ← pow_two, Complex.exp_add, Complex.exp_add,
    Complex.exp_log
      (mul_ne_zero (by norm_num) (Matrix.det_vandermonde_ne_zero_iff.mpr (far_inj k))),
    Complex.exp_sum, det_half]
  have nz (i : Fin k) : crossTerm i t ≠ 0 := fun h ↦ (cross_pos i t).ne' (by rw [h]; rfl)
  simp_rw [Complex.exp_log (nz _)]; unfold phase; ring

/-- **A positive half-twist of two planar points has discriminant winding one.**

Fix $k\ge0$ additional points at the real numbers $3,4,\ldots,k+2$ (none when $k=0$). Move
the first two points along $-\exp(\pi i t)$ and $\exp(\pi i t)$ for $0\le t\le1$, leaving the
others fixed. This is a closed loop of unordered configurations: it exchanges the first two
labels. The winding of the squared Vandermonde about zero along this loop is $+1$, not merely
an unspecified odd integer.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.1, Theorem 1.7, pp. 29–30 (positive winding generator), and §4.K,
Example 4K.4, p. 481 (unordered root coordinates), as background. The half-twist winding
computation is derived here. -/
theorem half_winding (k : ℕ) : (winding _ (halfClass k)).toAdd = 1 := by
  apply winding_calc (halfTwist k) (halfLog k) (log_half k)
  change
    (2 : ℂ) *
        (Complex.log (2 * detV (far k)) + ((1 : unitInterval).val : ℂ) * Real.pi * I +
          ∑ i : Fin k, (crossTerm i 1).log) =
      ((1 : ℤ) : ℂ) * period +
        2 *
          (Complex.log (2 * detV (far k)) + ((0 : unitInterval).val : ℂ) * Real.pi * I +
            ∑ i : Fin k, (crossTerm i 0).log)
  have eq (i : Fin k) : crossTerm i 1 = crossTerm i 0 := by simp [crossTerm, phase0, phase1]
  simp_rw [eq]
  simp only [period, show (1 : unitInterval).val = (1 : ℝ) from rfl,
    show (0 : unitInterval).val = (0 : ℝ) from rfl, Complex.ofReal_one,
    Complex.ofReal_zero]
  ring

private def blend (u v : Ordered n) (t : ℂ) (i : Fin n) :=
  u.val i + t * (v.val i - u.val i)

private theorem joined (u v : Ordered n) : Joined u v := by
  let bad := {t : ℂ | ¬Injective (blend u v t)}
  let cross (p : Fin n × Fin n) :=
    (u.val p.2 - u.val p.1) / ((v.val p.1 - u.val p.1) - (v.val p.2 - u.val p.2))
  have finite : bad.Finite :=
    (finite_range cross).subset
      (by
        intro t h; obtain ⟨i, j, e, ne⟩ := not_injective_iff.mp h
        have f : t * ((v.val i - u.val i) - (v.val j - u.val j)) = u.val j - u.val i := by
          dsimp [blend] at e; linear_combination e
        have hn : (v.val i - u.val i) - (v.val j - u.val j) ≠ 0 := by
          intro zero
          rw [zero, mul_zero] at f; exact ne (u.property (by linear_combination f))
        exact ⟨(i, j), ((eq_div_iff hn).mpr f).symm⟩)
  have h0 : (0 : ℂ) ∈ badᶜ := fun h ↦
    h (fun _ _ he ↦ u.property (by simpa [blend] using he))
  have h1 : (1 : ℂ) ∈ badᶜ := fun h ↦
    h (fun _ _ he ↦ v.property (by simpa [blend] using he))
  let p :=
    (finite.countable.isPathConnected_compl_of_one_lt_rank (E := ℂ)
          (by rw [Complex.rank_real_complex]; norm_num)).joinedIn
      _ h0 _ h1
  refine
    ⟨⟨⟨fun t ↦ ⟨blend u v (p.somePath t), not_not.mp (p.somePath_mem t)⟩,
          Continuous.subtype_mk ?_ _⟩,
        ?_, ?_⟩⟩
  · apply continuous_pi; intro i; unfold blend; fun_prop
  · apply Subtype.ext; funext i; simp [blend]
  · apply Subtype.ext; funext i; simp [blend]

/-! ## A full turn of all points -/

private def turn (t : unitInterval) : ℂ :=
  ((t.val : ℂ) * period).exp

private lemma turn0 : turn 0 = 1 := by simp [turn]

private lemma turn1 : turn 1 = 1 := by simp [turn, period, Complex.exp_two_pi_mul_I]

private def rotate (u : Ordered n) (t : unitInterval) : Ordered n :=
  ⟨fun i ↦ turn t * u.val i, fun _ _ e ↦
    u.property (mul_left_cancel₀ (Complex.exp_ne_zero _) e)⟩

private def rotation (u : Ordered n) : Path u u where
  toFun t := rotate u t
  continuous_toFun := by
    apply Continuous.subtype_mk; apply continuous_pi; intro i
    change Continuous (fun t : unitInterval ↦ turn t * u.val i); unfold turn; fun_prop
  source' :=
    Subtype.ext (funext fun i ↦ by change turn 0 * _ = u.val i; rw [turn0, one_mul])
  target' :=
    Subtype.ext (funext fun i ↦ by change turn 1 * _ = u.val i; rw [turn1, one_mul])

def fullTwist (u : Ordered n) : FundamentalGroup (Base n) (forget u) :=
  .of (.mk ((rotation u).map ordering_cover.continuous))

private lemma det_scale (a : ℂ) (v : Fin n → ℂ) :
    detV (fun i ↦ a * v i) = a ^ (n.choose 2) * detV v := by
  induction n with
  | zero => simp [detV, Matrix.det_vandermonde]
  | succ n ih =>
    let q := fun i : Fin n ↦ v i.succ
    have e : v = Fin.cons (v 0) q := (Fin.cons_self_tail v).symm
    have f : (fun i ↦ a * v i) = Fin.cons (a * v 0) (fun i ↦ a * q i) :=
      (Fin.cons_self_tail _).symm
    rw [f, det_cons, ih, e, det_cons]
    change _ = (a ^ ((n + 1).choose 2)) * ((∏ i : Fin n, (q i - v 0)) * detV q)
    simp only [Fin.cons_zero, ← mul_sub, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.choose_succ_succ, Nat.choose_one_right,
      pow_add]
    ring

/-- **A full rotation of $n$ distinct planar points has discriminant winding $n(n-1)$.**

Start with any ordered tuple of $n$ distinct complex points, rotate all points simultaneously
by $\exp(2\pi i t)$ for $0\le t\le1$, and forget their order. The winding of the squared
Vandermonde of the resulting loop around zero is $n(n-1)$. Every individual label returns to
its initial position; the winding is zero in degrees zero and one.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.1, Theorem 1.7, pp. 29–30 (positive winding generator), and §4.K,
Example 4K.4, p. 481 (unordered root coordinates), as background. The rotation formula is
derived here. -/
theorem full_winding (u : Ordered n) :
    (winding _ (fullTwist u)).toAdd = (n : ℤ) * ((n : ℤ) - 1) := by
  let z := (vandermondeUnit u : ℂ)
  let L : C(unitInterval, ℂ) :=
    ⟨fun t ↦ 2 * (z.log + ((n.choose 2 : ℕ) : ℂ) * ((t.val : ℂ) * period)), by fun_prop⟩
  have c : ∀ t : unitInterval, (L t).exp = (discriminant (forget (rotate u t)) : ℂ) :=
    by
    intro t; rw [disc_forget]
    change (2 * (z.log + _)).exp = (detV (fun i ↦ turn t * u.val i)) ^ 2
    rw [two_mul, Complex.exp_add, ← pow_two, Complex.exp_add,
      Complex.exp_log (Units.ne_zero _), Complex.exp_nat_mul, det_scale]
    unfold turn; change _ = (_ * z) ^ 2; ring
  apply winding_calc _ L c
  have h : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Even.two_dvd (Nat.even_mul_pred_self n))]
  change
    2 * (z.log + ((n.choose 2 : ℕ) : ℂ) * (((1 : unitInterval).val : ℂ) * period)) =
      _ + 2 * (z.log + ((n.choose 2 : ℕ) : ℂ) * (((0 : unitInterval).val : ℂ) * period))
  simp only [show (1 : unitInterval).val = (1 : ℝ) from rfl,
    show (0 : unitInterval).val = (0 : ℝ) from rfl, Complex.ofReal_one, Complex.ofReal_zero,
    one_mul, zero_mul, mul_zero, add_zero]
  push_cast
  cases n with
  | zero => simp
  | succ
    m =>
    have h' : (2 : ℂ) * ((m + 1).choose 2 : ℕ) = ((m : ℂ) + 1) * m := by exact_mod_cast h
    push_cast; linear_combination period * h'

/-! ## Images at arbitrary basepoints and transport of a root -/

private abbrev orderMap : C(Ordered n, Base n) :=
  ⟨forget, ordering_cover.continuous⟩

private lemma pure_range (u : Ordered n) (g : FundamentalGroup _ (forget u)) :
    permutation u g = 1 ↔ g ∈ (FundamentalGroup.map orderMap u).range := by
  have e := ordering_cover.isCoveringMap.mem_range_mapOfEq_iff_monodromy_eq (atOrder u) g
  rw [show
      FundamentalGroup.mapOfEq ⟨forget, ordering_cover.isCoveringMap.continuous⟩
          (atOrder u).property =
        FundamentalGroup.map orderMap u
      from FundamentalGroup.mapOfEq_rfl ..] at e
  apply Iff.trans _ e.symm; rw [Subtype.ext_iff, ← endpoint]
  change _ ↔ (permutation u g)⁻¹ • u = u
  constructor
  · intro h; rw [h, inv_one, one_smul]
  · intro h
    exact
      inv_eq_one.mp
        (IsCancelSMul.right_cancel' _ (1 : Perm (Fin n)) u (h.trans (one_smul _ _).symm))

private lemma half_sq (k : ℕ) : permutation (moving k 0) (halfClass k ^ 2) = 1 := by
  rw [map_pow, half_permutation, pow_two]; exact Equiv.swap_mul_self ..

private lemma half_powers (k : ℕ) (m : ℤ) : (winding _ ((halfClass k) ^ m)).toAdd = m := by
  rw [map_zpow]; change m • (winding _ (halfClass k)).toAdd = _
  rw [half_winding, zsmul_eq_mul, mul_one]; exact Int.cast_id

private lemma primitive (k : ℕ) (u : Ordered (k + 2)) :
    ∃ g : FundamentalGroup _ (forget u),
      (winding _ g).toAdd = 1 ∧ permutation u (g ^ 2) = 1 := by
  let u₀ := moving k 0
  let p := (joined u₀ u).somePath
  let q : Path (forget u₀) (forget u) := p.map orderMap.continuous
  let f := nzDisc (n := k + 2)
  let a := fundamentalGroupMulEquivOfPath q
  let b := fundamentalGroupMulEquivOfPath (q.map f.continuous)
  let goal := (logEquiv (f (forget u))).symm (Multiplicative.ofAdd (1 : ℤ))
  let m := (logEquiv (f (forget u₀)) (b.symm goal)).toAdd
  let h := (halfClass k) ^ m
  refine ⟨a h, ?_, ?_⟩
  · have eq : FundamentalGroup.map f (forget u₀) h = b.symm goal :=
      (logEquiv _).injective (Multiplicative.toAdd.injective (half_powers k m))
    change
      ((logEquiv _)
            (FundamentalGroup.map f (forget u)
              (fundamentalGroupMulEquivOfPath q h))).toAdd =
        1
    rw [map_fundamentalGroupMulEquivOfPath f q h, eq]
    change ((logEquiv _) (b (b.symm goal))).toAdd = 1; rw [b.apply_symm_apply]
    exact congrArg Multiplicative.toAdd ((logEquiv _).apply_symm_apply _)
  · have hp : permutation u₀ (h ^ 2) = 1 := by
      change permutation u₀ (((halfClass k) ^ m) ^ 2) = _
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, map_zpow, half_sq,
        one_zpow]
    obtain ⟨l, hl⟩ := (pure_range _ _).mp hp
    apply (pure_range ..).mpr; refine ⟨fundamentalGroupMulEquivOfPath p l, ?_⟩
    rw [map_fundamentalGroupMulEquivOfPath orderMap p l, hl]; exact map_pow a h 2

theorem winding_surjective (k : ℕ) (b : Base (k + 2)) : Surjective (winding b) := by
  obtain ⟨u, rfl⟩ := ordering_cover.surjective b; obtain ⟨g, h, -⟩ := primitive k u
  intro m; refine ⟨g ^ m.toAdd, Multiplicative.toAdd.injective ?_⟩; rw [map_zpow]
  change m.toAdd • (winding _ g).toAdd = m.toAdd; rw [h, zsmul_eq_mul, mul_one]
  exact Int.cast_id

/-- **Loops returning all planar labels realize exactly the even discriminant windings.**

Let $n\ge2$ and start at any ordering of $n$ distinct complex points. An integer $w$ is the
winding around zero of the squared Vandermonde along a loop of unordered configurations that
returns every label to its initial position if and only if $w$ is even. Without the
requirement that every label return, every integer occurs.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.1, Theorem 1.7, pp. 29–30 (positive winding generator), and §4.K,
Example 4K.4, p. 481 (unordered root coordinates), as background. The exact pure winding image
is derived here. -/
theorem pure_winding_iff (k : ℕ) (u : Ordered (k + 2)) (w : ℤ) :
    (∃ g : FundamentalGroup _ (forget u), permutation u g = 1 ∧ (winding _ g).toAdd = w) ↔
      Even w := by
  constructor
  · rintro ⟨g, pg, rfl⟩; have h := parity u g; rw [pg, map_one, neg_one_zpow_eq_ite] at h
    split at h
    · assumption
    · exact False.elim ((by decide : (1 : ℤˣ) ≠ -1) h)
  · rintro ⟨m, rfl⟩; obtain ⟨g, h, e⟩ := primitive k u
    refine ⟨(g ^ 2) ^ m, by rw [map_zpow, e, one_zpow], ?_⟩; rw [map_zpow, map_pow]
    change m • (2 • (winding _ g).toAdd) = _; rw [h]; simp; ring

lemma vandermonde_value (u : Ordered n) :
    (vandermondeUnit u : ℂ) = ∏ i, ∏ j ∈ Finset.Ioi i, (u.val j - u.val i) :=
  Matrix.det_vandermonde _

lemma disc_product (u : Ordered n) :
    (discriminant (forget u) : ℂ) = (∏ i, ∏ j ∈ Finset.Ioi i, (u.val j - u.val i)) ^ 2 := by
  rw [disc_forget, Units.val_pow_eq_pow_val, vandermonde_value]

private abbrev rootBase (n : ℕ) :=
  Function.Pullback (discriminant (n := n)) square

lemma full_permutation (u : Ordered n) : permutation u (fullTwist u) = 1 :=
  (pure_range ..).mpr ⟨.of (.mk (rotation u)), by rfl⟩

private lemma lift_root {u : Ordered n} (g : FundamentalGroup _ (forget u))
    (r : Function.Pullback.fst (f := discriminant (n := n)) (g := square) ⁻¹' {forget u}) :
    (((root_covering.monodromy g.asHom r).val).val.2 : ℂˣ) =
      signUnit (permutation u g) * r.val.val.2 := by
  obtain ⟨c, e⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
  obtain rfl : g = .of (.mk c) := CategoryTheory.End.ext e.symm
  let a := ordering_cover.isCoveringMap.liftPath c.toContinuousMap u c.source
  have fa (t : unitInterval) : forget (a t) = c t :=
    congrFun (ordering_cover.isCoveringMap.liftPath_lifts ..) t
  let v := vandermondeUnit u
  let z := r.val.val.2
  have hz : v ^ 2 = z ^ 2 :=
    (disc_forget u).symm.trans
      ((congrArg discriminant r.property.symm).trans r.val.property)
  let L : C(unitInterval, rootBase n) :=
    ⟨fun t ↦
      ⟨(c t, vandermondeUnit (a t) / v * z), by
        change discriminant (c t) = (vandermondeUnit (a t) / v * z) ^ 2
        rw [← fa, disc_forget, mul_pow, div_pow, ← hz, div_mul_cancel]⟩,
      by
      apply Continuous.subtype_mk
      exact
        c.continuous.prodMk
          (((vandermondeUnit.continuous.comp a.continuous).div_const v).mul
            continuous_const)⟩
  have start : L 0 = r.val :=
    Subtype.ext
      (Prod.ext (c.source.trans r.property.symm)
        (by
          change vandermondeUnit (a 0) / v * z = z
          rw [show a 0 = u from ordering_cover.isCoveringMap.liftPath_zero ..]; simp [v]))
  rw [root_covering.monodromy_eq_apply_one (Γ := L) rfl start]
  change vandermondeUnit (a 1) / v * z = _
  let σ := permutation u (.of (.mk c))
  have end' : a 1 = σ⁻¹ • u := (endpoint u (.of (.mk c))).symm
  rw [end', vandermonde_relabel, Perm.sign_inv]
  change signUnit σ * v / v * z = signUnit σ * z; rw [mul_div_cancel_right]

theorem root_transport (u : Ordered n) (g : FundamentalGroup _ (forget u))
    (r : Function.Pullback.fst (f := discriminant (n := n)) (g := square) ⁻¹' {forget u}) :
    (root_covering.monodromy g.asHom r).val.val.2 =
      (-1 : ℂˣ) ^ (winding _ g).toAdd * r.val.val.2 :=
  by rw [lift_root, signUnit, parity, map_zpow]; congr 2; apply Units.ext; simp

theorem no_square_root (k : ℕ) :
    ¬∃ f : C(Base (k + 2), ℂˣ), ∀ b, f b ^ 2 = discriminant b := by
  rintro ⟨f, h⟩; let u := moving k 0; let b := forget u
  let r (s : Base (k + 2)) : rootBase (k + 2) := ⟨(s, f s), (h s).symm⟩
  have cont : Continuous r := (continuous_id.prodMk f.continuous).subtype_mk _
  let a : Function.Pullback.fst (f := discriminant (n := k + 2)) (g := square) ⁻¹' { b } :=
    ⟨r b, rfl⟩
  let loop := halfTwist k; let L := loop.map cont
  have fixed : (root_covering.monodromy (.mk loop) a).val = r b :=
    (root_covering.monodromy_eq_apply_one (e := a) (Γ := L.toContinuousMap) rfl
          L.source).trans
      L.target
  have flip := root_transport u (halfClass k) a; rw [half_winding, zpow_one] at flip
  change (root_covering.monodromy (.mk loop) a).val.val.2 = (-1 : ℂˣ) * _ at flip
  rw [fixed] at flip; change f b = (-1) * f b at flip
  have absurd := mul_eq_right.mp flip.symm; have t := congrArg Units.val absurd
  norm_num at t

lemma moving_left (k : ℕ) (t : unitInterval) :
    (moving k t).val 0 = -((t.val : ℂ) * Real.pi * I).exp := by rfl

lemma moving_right (k : ℕ) (t : unitInterval) :
    (moving k t).val (Fin.succ (0 : Fin (k + 1))) = ((t.val : ℂ) * Real.pi * I).exp := by
  rfl

lemma moving_fixed (t : unitInterval) (i : Fin n) :
    (moving n t).val i.succ.succ = (i.val : ℂ) + 3 := by rfl

lemma square_pure (k : ℕ) :
    permutation (moving k 0) (halfClass k ^ 2) = 1 ∧
      (winding _ (halfClass k ^ 2)).toAdd = 2 :=
  by
  refine ⟨half_sq _, ?_⟩; rw [map_pow]; change 2 • (winding _ (halfClass k)).toAdd = _
  rw [half_winding]; decide

lemma winding_log {b : Base n} (c : Path b b) (L : C(unitInterval, ℂ))
    (h : ∀ t, (L t).exp = (discriminant (c t) : ℂ)) :
    L 1 - L 0 = ((winding b (.of (.mk c))).toAdd : ℂ) * (2 * Real.pi * I) := by
  obtain ⟨k, hk⟩ :=
    Complex.exp_eq_exp_iff_exists_int.mp ((h 1).trans (by rw [c.target, ← c.source, h]))
  rw [winding_calc c L h k (by rw [hk]; ring), hk]; ring

abbrev orientationProjection (q : Orientation n) : Base n :=
  (rootMap q).fst

lemma orientationProjection_apply (u : Ordered n) :
    orientationProjection (oriented u) = forget u := by rfl

private lemma orientation_bijective_of_subsingleton [Subsingleton (Fin n)] :
    Bijective (orientationProjection (n := n)) := by
  constructor
  · rintro ⟨u⟩ ⟨v⟩ h
    obtain ⟨g, hg⟩ := ordering_cover.apply_eq_iff_mem_orbit.mp (show forget u = forget v from h)
    have he : g = 1 := Subsingleton.elim _ _
    change g • v = u at hg
    rw [he, one_smul] at hg; exact congrArg oriented hg.symm
  · intro b; obtain ⟨u, rfl⟩ := ordering_cover.surjective b; exact ⟨oriented u, rfl⟩

theorem orientation_cover : IsCoveringMap (orientationProjection (n := n)) := by
  rcases subsingleton_or_nontrivial (Fin n) with hs | hn
  · have lh : IsLocalHomeomorph (orientationProjection (n := n)) :=
      root_covering.isLocalHomeomorph.comp local_root
    exact (lh.toHomeomorphOfBijective orientation_bijective_of_subsingleton).isCoveringMap
  · exact root_covering.comp_homeomorph rootHomeomorph

lemma orientation_card_of_subsingleton [Subsingleton (Fin n)] (b : Base n) :
    Nat.card (orientationProjection ⁻¹' {b}) = 1 := by
  obtain ⟨q, h⟩ := orientation_bijective_of_subsingleton.surjective b
  let _ : Unique (orientationProjection ⁻¹' {b}) :=
    ⟨⟨⟨q, h⟩⟩, fun x ↦ Subtype.ext
      (orientation_bijective_of_subsingleton.injective (x.2.trans h.symm))⟩
  exact Nat.card_unique

lemma root_coordinates [Nontrivial (Fin n)] (u : Ordered n) :
    (rootHomeomorph (oriented u)).val = (forget u, vandermondeUnit u) := by rfl

private def pullbackFiber {B E T : Type*} (f : B → T) (p : E → T) (b : B) :
    (Function.Pullback.fst (f := f) (g := p) ⁻¹' {b}) ≃ (p ⁻¹' {f b}) where
  toFun z := ⟨z.val.snd, z.val.property.symm.trans (congrArg f z.2)⟩
  invFun z := ⟨⟨(b, z.val), z.2.symm⟩, rfl⟩
  left_inv z := Subtype.ext (Subtype.ext (Prod.ext z.2.symm rfl))
  right_inv _ := rfl

lemma orientation_card [Nontrivial (Fin n)] (b : Base n) :
    Nat.card (orientationProjection ⁻¹' {b}) = 2 := by
  let E := (rootHomeomorph (n := n)).toEquiv.subtypeEquivOfSubtype (p := fun r ↦ r.fst = b)
  let F := pullbackFiber (discriminant (n := n)) square b
  let h := Complex.isQuotientCoveringMap_npow 2
  obtain ⟨q, hq⟩ := h.surjective (discriminant b)
  let G := h.fiberEquivGroup (x := discriminant b) ⟨q, hq⟩
  calc
    _ = Nat.card (powMonoidHom (α := ℂˣ) 2).ker := Nat.card_congr (E.trans (F.trans G))
    _ = Nat.card (rootsOfUnity 2 ℂ) := by rw [rootsOfUnity_eq_ker]
    _ = 2 := Complex.card_rootsOfUnity 2

lemma oriented_eq_iff (u v : Ordered n) :
    oriented u = oriented v ↔ ∃ s : Perm (Fin n), Perm.sign s = 1 ∧ s • v = u := by
  rw [altCover.apply_eq_iff_mem_orbit]
  exact ⟨fun ⟨s, h⟩ ↦ ⟨s.val, s.property, h⟩, fun ⟨s, h, e⟩ ↦ ⟨⟨s, h⟩, e⟩⟩

private instance ordPC : PathConnectedSpace (Ordered n) :=
  ⟨⟨⟨far n, far_inj n⟩⟩, joined⟩

private lemma perm_surj (u : Ordered n) : Surjective (permutation u) :=
  (MulEquiv.inv' (Perm (Fin n))).symm.surjective.comp
    (ordering_cover.fundamentalGroupToMulOpposite_surjective (atOrder u))

/-- **Endpoint permutation and discriminant winding have just one compatibility condition.**

Given any ordering of $n\ge2$ distinct complex points, any permutation $\sigma$ of its
labels, and any integer $w$, there exists a loop of unordered configurations whose labeled
continuations give exactly $\sigma$ and whose squared Vandermonde winds $w$ times about zero
if and only if $\operatorname{sgn}(\sigma)=(-1)^w$. This characterizes the image of the pair
of invariants; it does not say that they classify loops up to homotopy.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.1, Theorem 1.7, pp. 29–30 (positive winding generator), and §4.K,
Example 4K.4, p. 481 (unordered root coordinates), as background. The joint realizability
criterion is derived here. -/
theorem joint_image (k : ℕ) (u : Ordered (k + 2)) (s : Perm (Fin (k + 2))) (w : ℤ) :
    (∃ g : FundamentalGroup _ (forget u), permutation u g = s ∧ (winding _ g).toAdd = w) ↔
      Perm.sign s = (-1 : ℤˣ) ^ w := by
  constructor
  · rintro ⟨g, rfl, rfl⟩; exact parity ..
  · intro h; obtain ⟨a, ha⟩ := perm_surj u s; let j := (winding _ a).toAdd
    have hj : (-1 : ℤˣ) ^ j = (-1 : ℤˣ) ^ w :=
      (parity u a).symm.trans ((congrArg Perm.sign ha).trans h)
    have diff : Even (w - j) :=
      by
      have q : (-1 : ℤˣ) ^ (w - j) = 1 := by rw [zpow_sub, ← hj, mul_inv_cancel]
      rw [neg_one_zpow_eq_ite] at q; split at q
      · assumption
      · exact False.elim ((by decide : (-1 : ℤˣ) ≠ 1) q)
    obtain ⟨p, hp, hp'⟩ := (pure_winding_iff k u (w - j)).mpr diff
    refine ⟨a * p, by rw [map_mul, ha, hp, mul_one], ?_⟩; rw [map_mul]
    change j + (winding _ p).toAdd = w; rw [hp']; abel

lemma small_discriminant {n : ℕ} (hn : n ≤ 1) (b : Base n) : discriminant b = 1 := by
  obtain ⟨u, rfl⟩ := ordering_cover.surjective b; apply Units.ext
  change (discriminant (forget u) : ℂ) = 1; rw [disc_product]; interval_cases n <;> simp

/-- **A global continuous discriminant square root exists only for zero or one point.**

Over the space of unordered configurations of $n$ distinct complex points with the quotient
topology, the squared Vandermonde $\Delta$ has a continuous square root valued in $\mathbb
C^\times$ if and only if $n\le1$. In those two exceptional degrees $\Delta$ is identically
one.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.1, Theorem 1.7, pp. 29–30 (positive winding generator), and §4.K,
Example 4K.4, p. 481 (unordered root coordinates), as background. The global square-root
criterion is derived here. -/
theorem square_root_iff (n : ℕ) :
    (∃ f : C(Base n, ℂˣ), ∀ b, f b ^ 2 = discriminant b) ↔ n ≤ 1 := by
  cases n with
  | zero =>
    exact
      ⟨fun _ ↦ by decide, fun h ↦
        ⟨.const _ 1, fun b ↦ by rw [small_discriminant h]; exact one_pow _⟩⟩
  | succ n =>
    cases n with
    | zero =>
      exact
        ⟨fun _ ↦ by decide, fun h ↦
          ⟨.const _ 1, fun b ↦ by rw [small_discriminant h]; exact one_pow _⟩⟩
    | succ k => exact ⟨fun h ↦ (no_square_root k h).elim, fun h ↦ by omega⟩

end RootWinding
