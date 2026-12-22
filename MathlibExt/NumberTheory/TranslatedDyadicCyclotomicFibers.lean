/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic

namespace MetaMathlibExt
namespace TranslatedSquare
open Polynomial Function IsCyclotomicExtension UniqueFactorizationMonoid
/-- The translated squaring map. -/
public def f {K : Type*} [CommRing K] (x : K) := (x-1)^2+1
/-- The order of a primitive root indexing a level. -/
public abbrev m (n : ℕ) := 2^(n+1)
/-- The polynomial of inverse images of zero at level n. -/
public noncomputable def P (K : Type*) [CommRing K] (n : ℕ) : K[X] := (X-1)^(2^n)+1
private lemma iter {K : Type*} [CommRing K] (n : ℕ) (x : K) : f^[n] x=(x-1)^(2^n)+1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',ih,pow_succ, pow_mul]; simp [f]
private lemma cy (K : Type*) [CommRing K] (n : ℕ) : cyclotomic (m n) K=X^(2^n)+1 := by
  rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]; simp [Finset.sum_range_succ,add_comm]
private lemma shift (K : Type*) [Field K] (n : ℕ) :
    taylorEquiv (-1:K) (cyclotomic (m n) K)=P K n := by
  rw [cy]; change taylor (-1:K) (X^(2^n)+1)=_; simp [taylor_apply,P,sub_eq_add_neg]
private lemma prim {K : Type*} [Field K] (n : ℕ) (nz : (2 : K) ≠ 0) (x : K) :
    f^[n] x=0 ↔ IsPrimitiveRoot (x-1) (m n) := by
  let instN : NeZero (m n:K) := ⟨by simpa [m] using pow_ne_zero (n+1) nz⟩
  rw [←isRoot_cyclotomic_iff,IsRoot.def,cy,eval_add,eval_pow,eval_X,eval_one,iter]
/-- The cyclotomic field of a preimage level over the rationals. -/
public abbrev L (n : ℕ) := CyclotomicField (m n) ℚ
public local instance ratNonzero (n : ℕ) : NeZero ((m n:ℕ):ℚ) := ⟨by positivity⟩
public local instance cyclo (n : ℕ) : IsCyclotomicExtension {m n} ℚ (L n) :=
  CyclotomicField.isCyclotomicExtension (m n) ℚ
/-- The root of unity that fixes an exponent system at one level. -/
public noncomputable abbrev z (n : ℕ) := zeta (m n) ℚ (L n)
/-- A leaf indexed by an invertible exponent. -/
public noncomputable def leaf (n : ℕ) (j : (ZMod (m n))ˣ) := 1+z n^(j:ZMod (m n)).val
/-- The exponent of an automorphism on the roots of unity. -/
public noncomputable def action (n : ℕ) : (L n ≃ₐ[ℚ] L n) ≃* (ZMod (m n))ˣ :=
  autEquivPow (L n) (cyclotomic.irreducible_rat (by positivity : 0<m n))
private lemma fiber (n : ℕ) (x : L n) : f^[n] x=0 ↔ ∃ j,x=leaf n j := by
  have h := zeta_spec (m n) ℚ (L n); rw [prim n (by norm_num),h.isPrimitiveRoot_iff]
  constructor
  · rintro ⟨i,hi,co,eq⟩; refine ⟨ZMod.unitOfCoprime i co,?_⟩
    rw [leaf,ZMod.coe_unitOfCoprime,ZMod.val_natCast,Nat.mod_eq_of_lt hi]
    linear_combination -eq
  · rintro ⟨j,rfl⟩; exact ⟨_,ZMod.val_lt _,ZMod.val_coe_unit_coprime j,by simp [leaf,z]⟩
private lemma faithful (n : ℕ) : Injective (leaf n) := by
  intro a b e; apply Units.ext; apply ZMod.val_injective
  apply (zeta_spec (m n) ℚ (L n)).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  exact add_left_cancel e
private lemma reg (n : ℕ) (σ : L n ≃ₐ[ℚ] L n) (j : (ZMod (m n))ˣ) :
    σ (leaf n j)=leaf n (action n σ*j) := by
  have a := autEquivPow_spec (L n) (cyclotomic.irreducible_rat (by positivity : 0<m n)) σ
  change σ (z n)=z n^(action n σ : ZMod (m n)).val at a
  rw [leaf,map_add,map_one,map_pow,a,←pow_mul,leaf,Units.val_mul,ZMod.val_mul]
  have r (k : ℕ) : (z n)^(k % m n)=(z n)^k := by
    have e := pow_mod_orderOf (z n) k
    rwa [←(zeta_spec (m n) ℚ (L n)).eq_orderOf] at e
  rw [r]
private lemma adjoin (n : ℕ) (j : (ZMod (m n))ˣ) : Algebra.adjoin ℚ {leaf n j}=⊤ := by
  let t := z n^(j:ZMod (m n)).val
  have ht : IsPrimitiveRoot t (m n) :=
    (zeta_spec _ ℚ _).pow_of_coprime _ (ZMod.val_coe_unit_coprime j)
  rw [←IsCyclotomicExtension.adjoin_primitive_root_eq_top ht]; apply le_antisymm
  · apply Algebra.adjoin_le; apply Set.singleton_subset_iff.mpr
    exact add_mem (one_mem _) (Algebra.subset_adjoin (Set.mem_singleton t))
  · apply Algebra.adjoin_le; apply Set.singleton_subset_iff.mpr
    have l := Algebra.subset_adjoin (R:=ℚ) (Set.mem_singleton (leaf n j))
    have e : t=leaf n j-1 := by simp [leaf,t]
    rw [e]; exact sub_mem l (one_mem _)
private lemma phi (n : ℕ) : (m n).totient=2^n := by
  simp [m,Nat.totient_prime_pow_succ Nat.prime_two]
private lemma rank (n : ℕ) : Module.finrank ℚ (L n)=2^n :=
  (IsCyclotomicExtension.finrank (L n) (cyclotomic.irreducible_rat (by positivity : 0<m n))).trans
    (phi n)
private lemma edge {K : Type*} [Field K] (n : ℕ) (ζ : K) (h : IsPrimitiveRoot ζ (m (n + 1)))
    (j : (ZMod (m (n + 1)))ˣ) :
    let d : m n ∣ m (n+1) := pow_dvd_pow 2 (by omega)
    f (1+ζ^(j:ZMod (m (n+1))).val)=1+(ζ^2)^((ZMod.unitsMap d j:ZMod (m n)).val) := by
  dsimp only; let k := (j:ZMod (m (n+1))).val
  have h₂ : IsPrimitiveRoot (ζ^2) (m n) := h.pow (by positivity) (by simp [m,pow_succ'])
  have e : (ZMod.unitsMap (pow_dvd_pow 2 (by omega : n+1≤n+1+1)) j:ZMod (m n))=(k:ZMod (m n)) := by
    rw [ZMod.unitsMap_def,Units.coe_map,MonoidHom.coe_ofClass,
      ←ZMod.natCast_zmod_val (j:ZMod (m (n+1))),map_natCast]
  have reduce : (ζ^2)^(k % m n)=(ζ^2)^k := by rw [h₂.eq_orderOf,pow_mod_orderOf]
  rw [e,ZMod.val_natCast,reduce]; simp [f,k,pow_right_comm,add_comm]
private lemma normalizeShift {K : Type*} [Field K] [DecidableEq K] (x : K[X]) :
    normalize (taylorEquiv (-1:K) x)=taylorEquiv (-1:K) (normalize x) := by
  simp only [normalize_apply,coe_normUnit,map_mul]
  change _ * C _= _ * taylor (-1:K) (C _)
  rw [taylor_C,show ((taylorEquiv (-1:K)) x).leadingCoeff=x.leadingCoeff from
    leadingCoeff_taylor _ _]
private lemma finiteFactors (K : Type*) [Field K] [Fintype K] [DecidableEq K] (n p h : ℕ)
    [Fact p.Prime] (q : Fintype.card K = p ^ h) (co : p.Coprime (m n)) :
    let e := orderOf (ZMod.unitOfCoprime _ (co.pow_left h))
    (∀ Q : K[X],Q∣P K n → Irreducible Q → Q.natDegree=e) ∧
    (normalizedFactors (P K n)).toFinset.card=2^n/e := by
  let T := taylorEquiv (-1:K); let C := cyclotomic (m n) K; have eq : T C=P K n := shift K n
  constructor
  · intro Q d i; have div : T.symm Q∣C := by
      rw [←T.symm_apply_apply C]; exact map_dvd T.symm (eq ▸ d)
    have ir := (MulEquiv.irreducible_iff T.symm).mpr i
    have eqD := natDegree_of_dvd_cyclotomic_of_irreducible q co div ir
    change (taylor (-(-1:K)) Q).natDegree=_ at eqD; rwa [natDegree_taylor] at eqD
  · let e1 := normalizedFactorsEquiv (f:=T) (normalizeShift (K:=K)) C
    classical
    have count (A : K[X]) : Nat.card {x // x ∈ normalizedFactors A}=
        (normalizedFactors A).toFinset.card := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_of_subtype _ (fun _ => Multiset.mem_toFinset)
    rw [←eq,←phi n,←normalizedFactors_cyclotomic_card q co,←count,←count]
    exact (Nat.card_congr e1).symm
private lemma two (K : Type*) [Field K] [CharP K 2] (n : ℕ) : P K n=X^(2^n) := by
  let primeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [P,sub_pow_char_pow,one_pow,sub_add_cancel]

private lemma countFiber (K : Type*) [Field K] [Fintype K] (n : ℕ) (nz : (2 : K) ≠ 0) :
    Nat.card {x : K // f^[n] x=0}=if m n∣Fintype.card K-1 then 2^n else 0 := by
  classical
  let B := primitiveRoots (m n) K
  let E : {x : K // f^[n] x=0} ≃ B :=
    { toFun x := ⟨x.val-1,(mem_primitiveRoots (by positivity : 0<m n)).mpr
        ((prim n nz x).mp x.prop)⟩
      invFun t := ⟨t.val+1,(prim n nz _).mpr (by
        rw [add_sub_cancel_right]
        exact (mem_primitiveRoots (by positivity : 0<m n)).mp t.prop)⟩
      left_inv x := Subtype.ext (sub_add_cancel ..)
      right_inv t := Subtype.ext (add_sub_cancel_right ..) }
  rw [Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_coe]; dsimp only [B]
  by_cases d : m n ∣ Fintype.card K-1
  · obtain ⟨u,hu⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α:=Kˣ)).mp inferInstance
    rw [Nat.card_eq_fintype_card,Fintype.card_units] at hu; obtain ⟨h,hh⟩ := d
    have eq : orderOf (u:K)=h*m n := by rw [orderOf_units,hu,hh,Nat.mul_comm]
    have hζ := (IsPrimitiveRoot.orderOf (u:K)).pow (by rw [orderOf_units]; exact orderOf_pos _) eq
    rw [hζ.card_primitiveRoots,phi,ite_eq_left ⟨h,hh⟩]
  · rw [ite_eq_right d,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]; intro x hx
    have hx := (mem_primitiveRoots (by positivity : 0<m n)).mp hx
    let u := Units.mk0 x (hx.ne_zero (by positivity)); have dv := orderOf_dvd_natCard u
    rw [←orderOf_units,show (u:K)=x by rfl,←hx.eq_orderOf,
      Nat.card_eq_fintype_card,Fintype.card_units] at dv
    exact d dv
private def mod16Cases (a : (ZMod 16)ˣ) : Prop :=
  (a=1 ∧ orderOf a=1) ∨ (((a:ZMod 16)=7 ∨ (a:ZMod 16)=9 ∨ (a:ZMod 16)=15) ∧ orderOf a=2) ∨
  (((a:ZMod 16)=3 ∨ (a:ZMod 16)=5 ∨ (a:ZMod 16)=11 ∨ (a:ZMod 16)=13) ∧ orderOf a=4)
private lemma sample (a : (ZMod 16)ˣ) : mod16Cases a := by
  have bypow : ∀ x : (ZMod 16)ˣ,x^4=1 ∧ (x^2=1 ↔ (x:ZMod 16)=1 ∨
      (x:ZMod 16)=7 ∨ (x:ZMod 16)=9 ∨ (x:ZMod 16)=15) := by decide +kernel
  have h := orderOf_dvd_of_pow_eq_one (bypow a).1; have nz := orderOf_pos a
  have d : orderOf a=1 ∨ orderOf a=2 ∨ orderOf a=4 := by
    have le := Nat.le_of_dvd (by decide : 0<4) h
    interval_cases k : orderOf a <;> simp_all
  rcases d with d|d|d
  · exact Or.inl ⟨orderOf_eq_one_iff.mp d,d⟩
  · have v := (bypow a).2.mp (d ▸ pow_orderOf_eq_one a); rcases v with v|v
    · have w : a=1 := Units.ext v; simp [w] at d
    · exact Or.inr (Or.inl ⟨v,d⟩)
  · have ne : a^2≠1 := by intro e; have dv := orderOf_dvd_of_pow_eq_one e; rw [d] at dv; omega
    exact Or.inr (Or.inr ⟨(by decide +kernel : ∀ x : (ZMod 16)ˣ,
      x^2≠1 → (x:ZMod 16)=3 ∨ (x:ZMod 16)=5 ∨
        (x:ZMod 16)=11 ∨ (x:ZMod 16)=13) _ ne,d⟩)

/-- The three finite Frobenius possibilities for residue classes modulo sixteen. -/
public def ModSixteen (a : (ZMod 16)ˣ) := mod16Cases a
/-- The edge connecting two adjacent levels with compatible primitive roots. -/
public def ParentRule (K : Type*) [Field K] (n : ℕ) (ζ : K) :=
  ∀ j : (ZMod (m (n+1)))ˣ,f (1+ζ^(j:ZMod (m (n+1))).val)=
    1+(ζ^2)^((ZMod.unitsMap (pow_dvd_pow 2 (by omega : n+1≤n+1+1)) j:ZMod (m n)).val)
end TranslatedSquare
open TranslatedSquare Polynomial Function UniqueFactorizationMonoid
attribute [local instance] ratNonzero cyclo

/-- **Frobenius cycles on every preimage level of a translated square.**
For f(X)=(X−1)²+1 and n≥1 one has fⁿ(X)=(X−1)^(2ⁿ)+1. Put m=2^(n+1) and let ζ be a
primitive m-th root of unity. The preimages of 0 are exactly the distinct 1+ζʲ for odd j
modulo m. Each one generates the splitting field ℚ(ζ) of degree 2ⁿ. A Galois automorphism
with exponent a sends 1+ζʲ to 1+ζᵃʲ. The group (ℤ/mℤ)× acts regularly; its complementary
cyclic subgroups generated by −1 and 5 have orders 2 and 2^(n−1). Adjacent levels are
related by f(1+ζʲ)=1+(ζ²)ʲ: restriction reduces the exponent modulo m/2.

In every finite field 𝔽q of odd order q=pʰ, each irreducible factor has degree e, the
multiplicative order of q modulo m, and there are 2ⁿ/e distinct factors. There are 2ⁿ
rational preimages if q≡1 modulo m and none otherwise. At n=3 the polynomial is
(X−1)⁸+1. For q≡1 modulo 16 it has eight linear factors; for q≡7,9,15 modulo 16 it
has four quadratic factors; for q≡3,5,11,13 modulo 16 it has two quartic factors.
In characteristic two the polynomial is X^(2ⁿ), so 0 is the only root.

Source: Rafe Jones, *Galois representations from pre-image trees: an arboreal survey*,
[introduction and §1.1, pp. 2–3](https://arxiv.org/pdf/1402.6018#page=2), contrasts this
abelian example with the Sylvester map. The splitting fields and factor degrees follow
from the translated power formula. -/
public theorem frobenius_cycles_on_every_preimage_level_of_a_translated_square :
    (∀ (K : Type*) [CommRing K] (n : ℕ) (x : K),f^[n] x=(x-1)^(2^n)+1) ∧
    (∀ n : ℕ,0<n → Injective (leaf n) ∧ (∀ x : L n,f^[n] x=0 ↔ ∃ j,x=leaf n j) ∧
      Module.finrank ℚ (L n)=2^n ∧ (∀ j,Algebra.adjoin ℚ {leaf n j}=⊤) ∧
      (∀ (σ : L n ≃ₐ[ℚ] L n) j,σ (leaf n j)=leaf n (action n σ*j)) ∧
      (Subgroup.zpowers (ZMod.unitFive : (ZMod (m n))ˣ)).IsComplement' (Subgroup.zpowers (-1)) ∧
      orderOf (ZMod.unitFive : (ZMod (m n))ˣ)=2^(n-1) ∧ orderOf (-1 : (ZMod (m n))ˣ)=2) ∧
    (∀ (K : Type*) [Field K] (n : ℕ) (ζ : K),IsPrimitiveRoot ζ (m (n+1)) → ParentRule K n ζ) ∧
    (∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K] (n p h : ℕ) [Fact p.Prime],
      (2:K)≠0 → Fintype.card K=p^h → ∀ co : p.Coprime (m n),
      let e := orderOf (ZMod.unitOfCoprime _ (co.pow_left h))
      (∀ Q : K[X],Q∣P K n → Irreducible Q → Q.natDegree=e) ∧
      (normalizedFactors (P K n)).toFinset.card=2^n/e ∧
      Nat.card {x : K // f^[n] x=0}=if m n∣Fintype.card K-1 then 2^n else 0) ∧
    (∀ a : (ZMod 16)ˣ,ModSixteen a) ∧
    (∀ (K : Type*) [Field K] [CharP K 2] (n : ℕ),P K n=X^(2^n)) := by
  refine ⟨fun _ _ => iter,?_,fun _ _ n ζ h j => edge n ζ h j,?_,sample,two⟩
  · intro n hn; refine ⟨faithful n,fiber n,rank n,adjoin n,reg n,
        ZMod.isComplement'_zpowers_unitFive_neg_one _,?_,?_⟩
    · rw [ZMod.orderOf_unitFive]; congr 1
    · have h : 1<2^n := Nat.one_lt_pow hn.ne' (by decide)
      have nt : Nontrivial (ZMod (m n)) := ZMod.nontrivial_iff.mpr (by simp [m,pow_succ])
      rw [Units.orderOf_neg_one,ZMod.ringChar_zmod_n]
      simp [m,pow_succ,show 2^n*2≠2 by omega]
  · intro K _ _ _ n p h _ nz q co; have v := finiteFactors K n p h q co
    exact ⟨v.1,v.2,countFiber _ _ nz⟩
end MetaMathlibExt
