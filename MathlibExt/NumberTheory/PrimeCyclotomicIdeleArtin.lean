/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Instances.ZMod
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# The global idelic exponent for the rational prime cyclotomic field

## References

* J. S. Milne, *Class Field Theory*, V, Example 4.10.
-/

namespace IsCyclotomicExtension
open Filter Topology
open scoped RestrictedProduct
local instance primeIdeleFactNatPrime (q : Nat.Primes) : Fact q.val.Prime := ⟨q.prop⟩
private noncomputable def valH (q : Nat.Primes) : ℚ_[q]ˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd x.val.valuation
  map_one' := Padic.valuation_one
  map_mul' x y := Padic.valuation_mul x.ne_zero y.ne_zero
private noncomputable abbrev U (q : Nat.Primes) := (valH q).ker
private abbrev F := Πʳ q : Nat.Primes, [ℚ_[q]ˣ,U q]
private abbrev I := ℝˣ × F
private lemma up (q : Nat.Primes) : IsOpen (U q : Set ℚ_[q]ˣ) := by
  have eq : (U q : Set ℚ_[q]ˣ) = {x | (1:ℝ)/(q:ℝ)<‖x.val‖ ∧ ‖x.val‖<(q:ℝ)} := by
    ext x; change x.val.valuation=0 ↔ _
    rw [Set.mem_ofPred_eq,Padic.norm_eq_zpow_neg_valuation x.ne_zero]
    have h : (1:ℝ)<q := by exact_mod_cast q.prop.one_lt
    rw [show (1:ℝ)/q=(q:ℝ)^(-1:ℤ) by simp,
      show (q:ℝ)^(-x.val.valuation)<q ↔ (q:ℝ)^(-x.val.valuation)<(q:ℝ)^(1:ℤ) by simp,
      zpow_lt_zpow_iff_right₀ h,zpow_lt_zpow_iff_right₀ h]; omega
  rw [eq]; exact (isOpen_lt continuous_const (_root_.Units.continuous_val.norm)).inter
    (isOpen_lt (_root_.Units.continuous_val.norm) continuous_const)
private noncomputable instance primeIdeleOpenValuationUnits :
    Fact (∀ q : Nat.Primes, IsOpen (U q : Set ℚ_[q]ˣ)) := ⟨up⟩
private instance primeIdeleRestrictedProductTopologicalGroup : IsTopologicalGroup F := by
  let : ∀ q : Nat.Primes, IsTopologicalGroup ℚ_[q]ˣ := fun q => inferInstance
  exact RestrictedProduct.isTopologicalGroup _
private noncomputable def part (p : Nat.Primes) (x : ℚ_[p]ˣ) : ℤ_[p]ˣ :=
  PadicInt.mkUnits (u := x.val*(p:ℚ_[p])^(-x.val.valuation)) (by
    rw [norm_mul,Padic.norm_p_zpow,Padic.norm_eq_zpow_neg_valuation x.ne_zero,
      ←zpow_add₀ (by exact_mod_cast p.prop.ne_zero : (p:ℝ)≠0)]; simp)
private lemma partval (p : Nat.Primes) (x : ℚ_[p]ˣ) :
    ((part p x).val:ℚ_[p])=x.val*(p:ℚ_[p])^(-x.val.valuation) := rfl
private noncomputable def unitH (p : Nat.Primes) : ℚ_[p]ˣ →* ℤ_[p]ˣ where
  toFun := part p
  map_one' := by apply _root_.Units.ext; apply Subtype.ext; rw [partval]; simp
  map_mul' x y := by
    apply _root_.Units.ext; apply Subtype.ext
    change ((part p (x*y)).val:ℚ_[p])=((part p x).val:ℚ_[p])*((part p y).val:ℚ_[p])
    rw [partval,partval,partval,_root_.Units.val_mul,Padic.valuation_mul x.ne_zero y.ne_zero,
      neg_add,zpow_add₀ (by exact_mod_cast p.prop.ne_zero : (p:ℚ_[p])≠0)]; ring
private noncomputable def sgn (p : Nat.Primes) : ℝˣ →* (ZMod p)ˣ where
  toFun x := if (x:ℝ)<0 then -1 else 1
  map_one' := by simp
  map_mul' x y := by
    change (if (x:ℝ)*y<0 then _ else _) = _
    rcases lt_or_gt_of_ne x.ne_zero with a|a <;> rcases lt_or_gt_of_ne y.ne_zero with b|b <;>
      simp [a,b,mul_neg_iff,not_lt.mpr (le_of_lt a),not_lt.mpr (le_of_lt b)]
private noncomputable def res (p : Nat.Primes) :=
  _root_.Units.map (PadicInt.toZMod (p := p)).toMonoidHom
private noncomputable def residue (p q : Nat.Primes) : (ZMod p)ˣ :=
  if h : q=p then 1 else _root_.Units.mk0 (q.val:ZMod p) (by
    intro d; exact h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp
      ((ZMod.natCast_eq_zero_iff ..).mp d)).symm))
private noncomputable def term (p q : Nat.Primes) (a : F) := residue p q ^ (a q).val.valuation
private lemma finiteTerms (p : Nat.Primes) (a : F) :
    Function.HasFiniteMulSupport (fun q => term p q a) := by
  have h := a.2; rw [eventually_cofinite] at h; apply h.subset; intro q m n
  exact m (by dsimp [term]; rw [show (a q).val.valuation=0 from n,zpow_zero])
private noncomputable def away (p : Nat.Primes) : F →* (ZMod p)ˣ where
  toFun a := ∏ᶠ q,term p q a
  map_one' := by simp [term]
  map_mul' a b := by
    rw [←finprod_mul_distrib (finiteTerms p a) (finiteTerms p b)]; apply finprod_congr; intro q
    change _^((a q).val*(b q).val).valuation=_^_ * _^_
    rw [Padic.valuation_mul (a q).ne_zero (b q).ne_zero,zpow_add]
private noncomputable def expo (p : Nat.Primes) : I →* (ZMod p)ˣ :=
  let ev : F →* ℚ_[p]ˣ := { toFun := fun x => x p, map_one' := rfl, map_mul' := fun _ _ => rfl }
  (sgn p).comp (MonoidHom.fst _ _) *
    ((res p).comp ((unitH p).comp (ev.comp (MonoidHom.snd _ _))))⁻¹ *
    (away p).comp (MonoidHom.snd _ _)
private lemma form (p : Nat.Primes) (x : I) :
    expo p x=sgn p x.1*(res p (part p (x.2 p)))⁻¹*away p x.2 := rfl
private noncomputable def diag (a : ℚˣ) : I :=
  (_root_.Units.map (Rat.castHom ℝ).toMonoidHom a,⟨fun q : Nat.Primes =>
    _root_.Units.map (Rat.castHom ℚ_[q]).toMonoidHom a,by
    apply Filter.eventually_cofinite.mpr
    apply (((a:ℚ).num.natAbs.primeFactors ∪ (a:ℚ).den.primeFactors).finite_toSet.preimage
      Subtype.val_injective.injOn).subset
    intro q h; by_contra H; apply h
    have : Fact q.val.Prime := ⟨q.prop⟩
    change ((a.val:ℚ_[q]).valuation)=0
    rw [Padic.valuation_ratCast,padicValRat.multiplicity_sub_multiplicity]
    suffices ¬(q.val:ℤ)∣a.val.num ∧ ¬q.val∣a.val.den by
      simp [multiplicity_eq_zero_of_not_dvd this.1,multiplicity_eq_zero_of_not_dvd this.2]
    simp only [Set.mem_preimage,Finset.coe_union,Set.mem_union,Finset.mem_coe,
      Nat.mem_primeFactors,not_or] at H
    exact ⟨fun d => H.1 ⟨q.prop,by simpa using Int.natAbs_dvd_natAbs.mpr d,
      Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr a.ne_zero)⟩,
      fun d => H.2 ⟨q.prop,d,a.val.den_ne_zero⟩⟩⟩)
private lemma atPrime (p l : Nat.Primes) :
    expo p (diag (_root_.Units.mk0 (l.val:ℚ) (by exact_mod_cast l.prop.ne_zero)))=1 := by
  let a : ℚˣ := _root_.Units.mk0 (l.val:ℚ) (by exact_mod_cast l.prop.ne_zero)
  have val (q : Nat.Primes) : ((diag a).2 q).val.valuation=if l=q then 1 else 0 := by
    change ((l.val:ℚ):ℚ_[q]).valuation=_; rw [Padic.valuation_ratCast]; by_cases e : l=q
    · subst q; simp [padicValRat.self l.prop.one_lt]
    · have nd : ¬q.val∣l.val := fun d => e
        (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop l.prop).mp d).symm)
      simp [padicValRat.of_nat,multiplicity_eq_zero_of_not_dvd nd,e]
  have far : away p (diag a).2=residue p l := by
    change (∏ᶠ q,term p q (diag a).2)=_
    rw [finprod_eq_single _ l (fun q h => by simp [term,val,Ne.symm h]),term,val]; simp
  have sign : sgn p (diag a).1=1 := by simp [sgn,diag,a,not_lt_of_ge (Nat.cast_nonneg _)]
  change expo p (diag a)=1; rw [form,far,sign,one_mul]; apply inv_mul_eq_one.mpr
  apply _root_.Units.ext
  by_cases e : l=p
  · subst l; simp only [residue,dite_eq_left]; have h : part p ((diag a).2 p)=1 := by
      apply _root_.Units.ext; apply Subtype.ext; rw [partval,val]; simp [a,diag,p.prop.ne_zero]
    rw [h,map_one]
  · simp only [residue,dite_eq_right e]; change PadicInt.toZMod (part p ((diag a).2 p)).val= _
    have h : (part p ((diag a).2 p)).val=(l.val:ℤ_[p]) := by
      apply Subtype.ext; rw [partval,val]; simp [e,diag,a]
    rw [h,map_natCast]; rfl
private lemma principal (p : Nat.Primes) (a : ℚˣ) : expo p (diag a)=1 := by
  let D : ℚˣ →* I := {
    toFun := diag
    map_one' := Prod.ext (map_one _) (DFunLike.ext _ _
      (fun q => (_root_.Units.map (Rat.castHom ℚ_[q]).toMonoidHom).map_one))
    map_mul' := fun a b => Prod.ext ((_root_.Units.map (Rat.castHom ℝ).toMonoidHom).map_mul a b)
      (DFunLike.ext _ _ (fun q => (_root_.Units.map (Rat.castHom ℚ_[q]).toMonoidHom).map_mul a b)) }
  let H := (expo p).comp D
  have hp (l : Nat.Primes) : H (_root_.Units.mk0 (l.val:ℚ)
      (by exact_mod_cast l.prop.ne_zero))=1 := atPrime p l
  have neg : H (-1)=1 := by
    have av (q : Nat.Primes) : ((diag (-1)).2 q).val.valuation=0 := by
      change ((-1:ℚ):ℚ_[q]).valuation=0; rw [Padic.valuation_ratCast]; simp
    have u : part p ((diag (-1)).2 p) = -1 := by
      apply _root_.Units.ext; apply Subtype.ext; rw [partval,av]; simp [diag]
    have aw : away p (diag (-1)).2=1 := by
      change (∏ᶠ q,term p q (diag (-1)).2)=1; simp only [term,av,zpow_zero,finprod_one]
    change expo p (diag (-1))=_; rw [form,u,aw]; simp [sgn,diag,res]
  have nat (n : ℕ) (nz : n≠0) : H (_root_.Units.mk0 (n:ℚ) (by exact_mod_cast nz))=1 := by
    induction n using Nat.recOnMul with
    | zero => contradiction
    | one => simp
    | prime l h => exact hp ⟨l,h⟩
    | mul a b ha hb =>
      have na := left_ne_zero_of_mul nz; have nb := right_ne_zero_of_mul nz
      rw [show _root_.Units.mk0 ((a*b:ℕ):ℚ) _ = _root_.Units.mk0 (a:ℚ) (by exact_mod_cast na)*
        _root_.Units.mk0 (b:ℚ) (by exact_mod_cast nb) from _root_.Units.ext (by simp),
        map_mul,ha na,hb nb,one_mul]
  let r := a.val; have num : r.num≠0 := Rat.num_ne_zero.mpr a.ne_zero
  have num1 : H (_root_.Units.mk0 (r.num:ℚ) (by exact_mod_cast num))=1 := by
    rcases le_or_gt 0 r.num with e|e
    · have equal : _root_.Units.mk0 (r.num:ℚ) (by exact_mod_cast num) =
          _root_.Units.mk0 (r.num.natAbs:ℚ) (by exact_mod_cast Int.natAbs_ne_zero.mpr num) :=
        _root_.Units.ext (by
          change (r.num:ℚ)=(r.num.natAbs:ℚ)
          exact (congrArg (Int.cast (R := ℚ)) (show r.num=(r.num.natAbs:ℤ) by
            rw [Int.natCast_natAbs,abs_of_nonneg e])).trans (Int.cast_natCast _))
      exact (congrArg H equal).trans (nat r.num.natAbs (Int.natAbs_ne_zero.mpr num))
    · have he : _root_.Units.mk0 (r.num:ℚ) (by exact_mod_cast num) =
          (-1)*_root_.Units.mk0 (r.num.natAbs:ℚ) (by exact_mod_cast Int.natAbs_ne_zero.mpr num) :=
        _root_.Units.ext (by
          change (r.num:ℚ)= -1*r.num.natAbs; rw [neg_one_mul]
          exact_mod_cast (by rw [Int.natCast_natAbs,abs_of_neg e,neg_neg] :
            r.num= -(r.num.natAbs:ℤ)))
      rw [he,map_mul,neg,nat r.num.natAbs (Int.natAbs_ne_zero.mpr num),one_mul]
  have den := nat r.den r.den_ne_zero
  have eq : a=_root_.Units.mk0 (r.num:ℚ) (by exact_mod_cast num)/
      _root_.Units.mk0 (r.den:ℚ) (by exact_mod_cast r.den_ne_zero) :=
    _root_.Units.ext r.num_div_den.symm
  change H a=1; calc
    _ = _ := congrArg H eq
    _ = _ := (map_div H _ _).trans (div_eq_one.mpr (num1.trans den.symm))

private lemma cont (p : Nat.Primes) : Continuous (expo p) := by
  apply continuous_of_continuousAt_one; rw [ContinuousAt,map_one]
  let N : Set I := {x | 0<(x.1:ℝ) ∧ (∀ q, x.2 q∈U q) ∧ ‖((x.2 p).val-1)‖<1}
  have op : IsOpen N := by
    have h := RestrictedProduct.isOpen_forall_mem (R := fun q : Nat.Primes => ℚ_[q]ˣ)
      (A := fun q => (U q:Set _)) (fun q => up q)
    have v : Continuous (fun x : I => (x.2 p).val) := _root_.Units.continuous_val.comp
      ((RestrictedProduct.continuous_eval (R := fun q : Nat.Primes => ℚ_[q]ˣ)
        (A := fun q => (U q:Set _)) p).comp continuous_snd)
    exact (isOpen_lt continuous_const (_root_.Units.continuous_val.comp continuous_fst)).inter
      ((h.preimage continuous_snd).inter (isOpen_lt (v.sub continuous_const).norm continuous_const))
  have hN : (1:I)∈N := ⟨by norm_num,fun q => (U q).one_mem,by simp⟩
  apply Filter.Tendsto.congr' (f₁ := fun _ : I => (1:(ZMod p)ˣ)) _ tendsto_const_nhds
  filter_upwards [op.mem_nhds hN] with x hx
  obtain ⟨pos,ints,close⟩ := hx; have z (q : Nat.Primes) : (x.2 q).val.valuation=0 := ints q
  have h : ((part p (x.2 p)).val:ℚ_[p])=(x.2 p).val := by rw [partval,z]; simp
  have h1 : (res p (part p (x.2 p)))=1 := by
    apply _root_.Units.ext; change PadicInt.toZMod (part p (x.2 p)).val=1
    apply sub_eq_zero.mp
    rw [←map_one PadicInt.toZMod,←map_sub,←RingHom.mem_ker,PadicInt.ker_toZMod,
      IsLocalRing.mem_maximalIdeal,PadicInt.mem_nonunits]
    change ‖(((part p (x.2 p)).val:ℚ_[p])-1)‖<1; rwa [h]
  rw [form,h1]; simp [sgn,not_lt.mpr pos.le,away,term,z]
private noncomputable def single (q : Nat.Primes) (x : ℚ_[q]ˣ) : I :=
  (1,RestrictedProduct.mulSingle (fun l => U l) q x)
private lemma isolated (p l : Nat.Primes) (x : ℚ_[l]ˣ) :
    expo p (single l x) = (if h : l=p then (res p (part p (h ▸ x)))⁻¹
      else residue p l ^ x.val.valuation) := by
  classical
  have aw : away p (single l x).2=residue p l ^ x.val.valuation := by
    change (∏ᶠ j,term p j _)=_; rw [finprod_eq_single _ l (fun j h => by
      simp [term,single,Pi.mulSingle_eq_of_ne h])]; simp [term,single]
  rw [form,aw,show (single l x).1=1 from rfl,map_one,one_mul]
  by_cases eq : l=p
  · subst l; simp [single,residue]
  · have h : (single l x).2 p=1 := by simp [single,Pi.mulSingle_eq_of_ne (Ne.symm eq)]
    rw [h]; change (res p (unitH p 1))⁻¹ *_=_; simp [eq]
private lemma onto (p : Nat.Primes) : Function.Surjective (expo p) := by
  intro a; let n := (a⁻¹.val).val
  have hu : IsUnit (n:ℤ_[p]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr (ZMod.val_coe_unit_coprime a⁻¹).symm)
  let u := hu.unit; let x := _root_.Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom u
  use single p x; rw [isolated,dite_eq_left rfl]; suffices res p (part p x)=a⁻¹ by simp [this]
  have hv : x.val.valuation=0 := by
    have h := Padic.norm_eq_zpow_neg_valuation x.ne_zero
    change ‖((u.val:ℤ_[p]):ℚ_[p])‖=_ at h; rw [PadicInt.norm_coe,PadicInt.norm_units] at h
    apply neg_eq_zero.mp; apply (zpow_right_inj₀ (by exact_mod_cast p.prop.pos : (0:ℝ)<p)
      (by exact_mod_cast p.prop.ne_one)).mp; simpa using h.symm
  have hx : part p x=u := by apply _root_.Units.ext; apply Subtype.ext; rw [partval,hv]; simp [x]
  rw [hx]; apply _root_.Units.ext; change PadicInt.toZMod u.val=_
  rw [show u.val=(n:ℤ_[p]) from hu.unit_spec,map_natCast]; exact ZMod.natCast_zmod_val _

open scoped Classical in
/-- **The prime cyclotomic Artin action on a rational idele is a signed product of local residues.**
Let $p$ be any prime. Write a rational idele $a$ as a real unit $a_\infty$ together with an
element $(a_q)_q$ of the restricted product, over all primes $q$, of the groups $\mathbb Q_q^\times$
relative to their valuation-zero subgroups. There is a continuous surjective homomorphism $\Phi$
from these ideles onto $(\mathbb Z/p\mathbb Z)^\times$ such that, whenever $a_p=u p^m$ with $u$ a
$p$-adic unit and $m\in\mathbb Z$,
$$\Phi(a)=\operatorname{sgn}(a_\infty)\,\bar u^{-1}\prod_{q\ne p}\bar q^{\,v_q(a_q)},$$
where $\operatorname{sgn}(a_\infty)$ is $-1$ if $a_\infty<0$ and $1$ otherwise, bars denote
residues modulo $p$, and $v_q$ is the $q$-adic valuation. The local factor at $p$ is thus the
inverse residue of the unit part of $a_p$. Moreover:
- $\Phi(a)=1$ for every principal idele $a$, that is, one with $a_\infty=r$ and $a_q=r$ for all
  $q$, for some nonzero rational $r$;
- for every cyclotomic extension $L$ of $\mathbb Q$ generated by the $p$th roots of unity there is
  a surjective homomorphism $\Psi$ from the ideles onto the group of $\mathbb Q$-automorphisms of
  $L$ such that $\Psi(a)(\zeta)=\zeta^{\Phi(a)}$ for every $\zeta\in L$ with $\zeta^p=1$;
- for every prime $q$, the idele equal to $q$ at the place $q$ and to $1$ at every other place
  (including the real one) has $\Phi$-value $q$ modulo $p$ if $q\ne p$, and $1$ if $q=p$.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
v4.03, V, Example 4.10, pp. 175–176. The individual local rules are printed. Their assembly into a
single finite-support product and the principal-idele verification are derived. -/
public theorem rational_prime_cyclotomic_idele_artin_formula (p : Nat.Primes) :
    letI : ∀ q : Nat.Primes, Fact q.val.Prime := fun q => ⟨q.prop⟩
    let U := fun q : Nat.Primes => (show ℚ_[q]ˣ →* Multiplicative ℤ from
      { toFun := fun a => Multiplicative.ofAdd a.val.valuation, map_one' := Padic.valuation_one,
        map_mul' := fun a b => Padic.valuation_mul a.ne_zero b.ne_zero }).ker
    let G := ℝˣ × Πʳ q : Nat.Primes, [ℚ_[q]ˣ,U q]
    ∃ Φ : G →* (ZMod p)ˣ, Continuous Φ ∧ Function.Surjective Φ ∧
      (∀ (a : G) (u : ℤ_[p]ˣ) (m : ℤ), (a.2 p).val=(u.val:ℚ_[p])*(p:ℚ_[p])^m →
        Φ a=(if (a.1:ℝ)<0 then -1 else 1)*(_root_.Units.map PadicInt.toZMod.toMonoidHom u)⁻¹*
          ∏ᶠ q : Nat.Primes,(if h : q=p then 1 else ZMod.unitOfCoprime q.val
            (q.prop.coprime_iff_not_dvd.mpr (fun d => h (Subtype.ext
              ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp d))))) ^ (a.2 q).val.valuation) ∧
      (∀ (r : ℚˣ) (a : G), (a.1:ℝ)=(r:ℚ) → (∀ q, (a.2 q).val=(r.val:ℚ_[q])) → Φ a=1) ∧
      (∀ (L : Type*) [Field L] [Algebra ℚ L] [IsCyclotomicExtension {p.val} ℚ L],
        ∃ Ψ : G →* (L ≃ₐ[ℚ] L), Function.Surjective Ψ ∧
          ∀ a (ζ : L), ζ^p.val=1 → Ψ a ζ=ζ^(Φ a).val.val) ∧
      ∀ (q : Nat.Primes), let a : G := (1,RestrictedProduct.mulSingle U q (_root_.Units.mk0
        (q.val:ℚ_[q]) (by exact_mod_cast q.prop.ne_zero)))
        (Φ a).val = if q=p then 1 else (q.val:ZMod p) := by
  intro U G; refine ⟨expo p,cont p,onto p,?_,?_,?_,?_⟩
  · intro a u m hm
    have uv : (u.val:ℚ_[p]).valuation=0 := by
      have h := Padic.norm_eq_zpow_neg_valuation (PadicInt.coe_ne_zero.mpr u.ne_zero)
      rw [PadicInt.norm_coe,PadicInt.norm_units] at h
      apply neg_eq_zero.mp; apply (zpow_right_inj₀ (by exact_mod_cast p.prop.pos : (0:ℝ)<p)
        (by exact_mod_cast p.prop.ne_one)).mp; simpa using h.symm
    have eq : (a.2 p).val.valuation=m := by
      rw [hm,Padic.valuation_mul (PadicInt.coe_ne_zero.mpr u.ne_zero)
        (zpow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)),uv,Padic.valuation_zpow,
        Padic.valuation_p]; ring
    have h : part p (a.2 p)=u := by
      apply _root_.Units.ext; apply Subtype.ext; rw [partval,eq,hm,mul_assoc,
        ←zpow_add₀ (by exact_mod_cast p.prop.ne_zero : (p:ℚ_[p])≠0)]; simp
    exact (form p a).trans (by
      congr 2
      · exact congrArg (fun z => (res p z)⁻¹) h
      )
  · intro r a inf fin; have eq : a=diag r := Prod.ext (_root_.Units.ext inf)
      (DFunLike.ext _ _ (fun q => _root_.Units.ext (fin q)))
    exact eq ▸ principal p r
  · intro L _ _ _; let e := autEquivPow L (Polynomial.cyclotomic.irreducible_rat p.prop.pos)
    refine ⟨e.symm.toMonoidHom.comp (expo p),e.symm.surjective.comp (onto p),?_⟩; intro a ζ h
    change e.symm (expo p a) ζ = _
    exact (autEquivPow_apply_of_pow_eq_one L (Polynomial.cyclotomic.irreducible_rat p.prop.pos)
      (e.symm (expo p a)) h).trans
      (congrArg (fun t : (ZMod p)ˣ => ζ^t.val.val) (e.apply_symm_apply _))
  · intro q; dsimp only; let t := _root_.Units.mk0 (q.val:ℚ_[q]) (by exact_mod_cast q.prop.ne_zero)
    change (expo p (single q t)).val=_
    have val := congrArg (_root_.Units.val : (ZMod p)ˣ → ZMod p) (isolated p q t)
    refine val.trans ?_; split
    · rename_i h; subst q
      have eq : part p (_root_.Units.mk0 (p.val:ℚ_[p]) (by exact_mod_cast p.prop.ne_zero))=1 := by
        apply _root_.Units.ext; apply Subtype.ext; rw [partval]; simp [p.prop.ne_zero]
      change ((res p (part p (_root_.Units.mk0 (p.val:ℚ_[p]) _)))⁻¹).val=_
      rw [eq,map_one,inv_one]; simp
    · rename_i h; change ((residue p q)^((q.val:ℚ_[q]).valuation)).val=_
      rw [Padic.valuation_p,zpow_one]; simp [residue,h]

end IsCyclotomicExtension
