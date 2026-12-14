/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic

/-! # Integral trades of common-start return counts -/

@[expose] public section
namespace JointReturns
open Finset IncidenceAlgebra

/-- **A bank's orbit inventory predicts the common-start reading for a subgroup probe.**
For a finite abelian switch group, supply a natural number of orbits of each stabilizer type.
A probe asks whether every group element in one subgroup fixes the same starting state. Each
orbit contributes its full number of cosets if its stabilizer contains that subgroup, and zero
otherwise. In particular the zero subgroup reads the size of the roster.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic word runs. The joint-return observation is local. Defined here. -/
noncomputable def mark {G : Type*} [AddCommGroup G] [Fintype G] (c : AddSubgroup G → ℕ)
    (P : AddSubgroup G) : ℕ := by
  classical
  let _:=Fintype.ofInjective (fun H : AddSubgroup G => (H : Set G)) SetLike.coe_injective
  exact ∑ H, if P≤H then H.index*c H else 0

private def total {H : Type*} [Fintype H] [PartialOrder H] [DecidableLE H] (v : H → ℤ) (p : H) :=
  ∑ h, if p≤h then v h else 0

private theorem delta {H : Type*} [Fintype H] [PartialOrder H] [LocallyFiniteOrder H]
    [DecidableLE H] [DecidableEq H] (p h : H) :
    total (fun z => mu ℤ z h) p = if p=h then 1 else 0 := by
  classical
  rw [←sum_Icc_mu_left p h]; dsimp only [total]
  rw [←sum_filter]; symm; apply sum_subset
  · intro z hz; exact mem_filter.mpr ⟨mem_univ _,(mem_Icc.mp hz).1⟩
  · intro z hz out; have le:=(mem_filter.mp hz).2
    exact apply_eq_zero_of_not_le (fun a => out (mem_Icc.mpr ⟨le,a⟩)) _

private theorem invert {H : Type*} [Fintype H] [PartialOrder H] [DecidableLE H]
    (u v : H → ℤ) (eq : ∀ i, total u i = total v i) : u = v := by
  classical
  apply funext; intro i
  induction i using (Finite.wellFounded_of_trans_of_irrefl (α:=H) (·>·)).induction with
  | h i ih =>
    let a:=fun x => if i≤x then u x else 0
    let b:=fun x => if i≤x then v x else 0
    have left:=sum_erase_add (s:=univ) a (mem_univ i)
    have right:=sum_erase_add (s:=univ) b (mem_univ i)
    have old : (∑ x∈univ.erase i,a x)=∑ x∈univ.erase i,b x := by
      apply sum_congr rfl; intro x hx; by_cases le:i≤x
      · simp [a,b,le,ih x (lt_of_le_of_ne le (Ne.symm (mem_erase.mp hx).1))]
      · simp [a,b,le]
    have sums : (∑ x,a x)=∑ x,b x := eq i
    rw [old,sums,←right] at left; have e:=add_left_cancel left
    simpa only [a,b,le_refl,ite_true] using e

private def legal {H : Type*} (n : H → ℕ) (m : H → ℤ) (z : ℤ) := ∀ h,(n h : ℤ) ∣ z*m h

private theorem existsStep {H : Type*} [Finite H] (n : H → ℕ) (m : H → ℤ) (pos : ∀ h, 0 < n h) :
    ∃ k : ℕ, 0<k ∧ legal n m k := by
  classical
  let _:=Fintype.ofFinite H
  refine ⟨∏ h,n h,prod_pos (fun h _ => pos h),?_⟩; intro h
  have a : (n h : ℤ) ∣ ((∏ h,n h : ℕ) : ℤ) := Int.ofNat_dvd.mpr (dvd_prod_of_mem n (mem_univ h))
  exact a.mul_right _

private theorem multiple {H : Type*} (n : H → ℕ) (m : H → ℤ) (k : ℕ) (pos : 0 < k)
    (ok : legal n m k) (minimal : ∀ t : ℕ, 0<t → legal n m t → k≤t)
    (t : ℤ) (b : legal n m t) : (k : ℤ) ∣ t := by
  by_contra no; have rem:=Int.emod_nonneg t (show (k:ℤ)≠0 by exact_mod_cast pos.ne')
  have hi:=Int.emod_lt_of_pos t (show 0<(k:ℤ) by exact_mod_cast pos)
  have nz : t%(k:ℤ)≠0 := fun e => no (Int.dvd_iff_emod_eq_zero.mpr e)
  have msk : legal n m (t%(k:ℤ)) := by
    intro i; rw [Int.emod_def,sub_mul]; apply Int.dvd_sub (b i)
    convert (ok i).mul_right (t/k) using 1; ring
  have q:=minimal (t%k).toNat (by omega) (by rw [Int.toNat_of_nonneg rem]; exact msk); omega

/-- **A finite subgroup calculation supplies the primitive missing-probe orbit trade.**
For a finite abelian group, fix the one subgroup whose common-return reading is withheld.
Use the integral Möbius column of that subgroup. Multiply it by the smallest positive integer
making every entry divisible by its stabilizer's coset index; divide entrywise by the indices.
The resulting signed numbers are orbit multiplicity differences. This definition requires no
optimization over state machines or possible roster sizes.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies state actions. The missing-probe inventory calculation is local. Defined here. -/
noncomputable def trade {G : Type*} [AddCommGroup G] [Fintype G] (P : AddSubgroup G) :
    AddSubgroup G → ℤ := by
  classical
  let _:=Fintype.ofInjective (fun H : AddSubgroup G => (H : Set G)) SetLike.coe_injective
  let _:=Fintype.toLocallyFiniteOrder (α:=AddSubgroup G)
  let m:=fun H => mu ℤ H P
  let k:=sInf {k : ℕ | 0<k ∧ ∀ H,(H.index:ℤ) ∣ (k:ℤ)*m H}
  exact fun H => (k*m H)/H.index

/-- **All rivals at one missing subgroup differ by a whole multiple of the same primitive trade.**
On a finite abelian switch group take two finite orbit inventories. They have identical
common-start readings at every subgroup other than the prescribed omitted probe if and only
if their signed per-stabilizer orbit differences form one integer multiple of the primitive
trade. The integer may be negative or zero. The assertion describes actual integral orbits,
not merely the nullspace of real-valued readings.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic state changes. The integral rival classification is local. Proved here. -/
theorem rivals {G : Type*} [AddCommGroup G] [Fintype G] (P : AddSubgroup G)
    (a b : AddSubgroup G → ℕ) :
    (∀ S, S≠P → mark a S=mark b S) ↔ ∃ z : ℤ,∀ H,(a H:ℤ)-b H=z*trade P H := by
  classical
  let _:=Fintype.ofInjective (fun H : AddSubgroup G => (H : Set G)) SetLike.coe_injective
  let _:=Fintype.toLocallyFiniteOrder (α:=AddSubgroup G)
  let n:=fun H : AddSubgroup G => H.index; let m:=fun H => mu ℤ H P
  let exist:=existsStep n m (fun _ => AddSubgroup.index_pos)
  let S : Set ℕ:={t | 0<t ∧ legal n m t}; let k:=sInf S
  have chosen : 0<k ∧ legal n m k := Nat.sInf_mem (show S.Nonempty from exist)
  obtain ⟨kpos,mod⟩ := chosen
  have infEq : sInf {t : ℕ | 0<t ∧ ∀ H,(n H:ℤ) ∣ (t:ℤ)*m H}=k := rfl
  have rule H : (n H:ℤ)*trade P H=k*m H := by
    unfold trade; change (n H:ℤ)*(((_ : ℕ):ℤ)*m H/n H)=k*m H
    rw [infEq]; exact Int.mul_ediv_cancel' (mod H)
  let v:=fun H => (n H:ℤ)*((a H:ℤ)-b H)
  have read (S) : total v S=(mark a S:ℤ)-mark b S := by
    dsimp only [mark,total,v,n]; push_cast; rw [←sum_sub_distrib]; apply sum_congr rfl
    intro H _; by_cases e:S≤H <;> simp [e,mul_sub]
  have calcRow (z : ℤ) (S) : total (fun H => z*m H) S=if S=P then z else 0 := by
    calc
      _ = z*total m S := by
        dsimp only [total]; rw [mul_sum]; apply sum_congr rfl; intro H _; split_ifs <;> ring
      _ = _ := by rw [show total m S=_ from delta S P]; split_ifs <;> ring
  constructor
  · intro same; let gap:=(mark a P:ℤ)-mark b P
    have eq : v=fun H => gap*m H := invert _ _ (fun S => by
      rw [read,calcRow]; by_cases e:S=P <;> simp_all [gap])
    have div : legal n m gap := fun H => ⟨_,(congrFun eq H).symm⟩
    obtain ⟨z,ez⟩:=multiple n m k kpos mod (fun t pos ok => Nat.sInf_le (s:=S) ⟨pos,ok⟩) gap div
    refine ⟨z,fun H => ?_⟩; have e:=congrFun eq H; have f:=rule H
    have pos : 0<(n H:ℤ) := by exact_mod_cast (AddSubgroup.index_pos (H:=H))
    apply mul_left_cancel₀ pos.ne'; change v H=(n H:ℤ)*(z*trade P H)
    rw [e,ez]; linear_combination z*f.symm
  · rintro ⟨z,eq⟩ S ne
    have pattern : v=fun H => (z*k)*m H := by
      funext H; dsimp only [v]; rw [eq]; linear_combination z*rule H
    have eqR:=read S; rw [pattern,calcRow,ite_eq_right ne] at eqR; omega
private theorem unitTrade {G : Type*} [AddCommGroup G] [Fintype G] (P : AddSubgroup G) :
    0<trade P P := by
  classical
  let _:=Fintype.ofInjective (fun H : AddSubgroup G => (H : Set G)) SetLike.coe_injective
  let _:=Fintype.toLocallyFiniteOrder (α:=AddSubgroup G)
  let n:=fun H : AddSubgroup G => H.index; let m:=fun H => mu ℤ H P
  let exist:=existsStep n m (fun _ => AddSubgroup.index_pos)
  let S : Set ℕ:={t | 0<t ∧ legal n m t}; let k:=sInf S
  have chosen : 0<k ∧ legal n m k := Nat.sInf_mem (show S.Nonempty from exist)
  have infEq : sInf {t : ℕ | 0<t ∧ ∀ H,(n H:ℤ) ∣ (t:ℤ)*m H}=k := rfl
  have h : (n P:ℤ)*trade P P=k*m P := by
    unfold trade; change (n P:ℤ)*(((_ : ℕ):ℤ)*m P/n P)=k*m P
    rw [infEq]; exact Int.mul_ediv_cancel' (chosen.2 P)
  have positive:=chosen.1; have pos := AddSubgroup.index_pos (H:=P)
  simp only [m,mu_self,mul_one] at h; by_contra! no; nlinarith

/-- **The positive trade is an attained smallest common roster for a nontrivial missing probe.**
Withhold one nonzero subgroup in a finite abelian switch group and observe all other subgroup
return counts, including the roster size. The positive and negative parts of the primitive
trade produce equal-size banks that agree on every retained probe and disagree on the missing
one. After possibly exchanging the banks, every distinguishable rival pair contains one copy
of these two parts in its inventories. Thus padding or cancelling shared orbits cannot lower
the number of starting states in the first ambiguous roster.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite state rosters. The extremal common-return trade is local. Proved here. -/
theorem minimum {G : Type*} [AddCommGroup G] [Fintype G] (P : AddSubgroup G) (non : P ≠ ⊥) :
    let U:=fun H => (trade P H).toNat; let V:=fun H => (-(trade P H)).toNat
    mark U ⊥=mark V ⊥ ∧ (∀ S,S≠P → mark U S=mark V S) ∧ mark U P≠mark V P ∧
    ∀ a b, (∀ S,S≠P → mark a S=mark b S) → mark a P≠mark b P →
      (∀ H,U H≤a H ∧ V H≤b H) ∨ (∀ H,U H≤b H ∧ V H≤a H) := by
  classical
  intro U V
  have common:=(rivals P U V).mpr ⟨1,fun H => by
    simpa only [one_mul] using Int.toNat_sub_toNat_neg (trade P H)⟩
  have distinguish : mark U P≠mark V P := by
    intro same; have all S : mark U S=mark V S := by
      by_cases e:S=P <;> first | exact e ▸ same | exact common S e
    let _:=Fintype.ofInjective (fun H : AddSubgroup G => (H : Set G)) SetLike.coe_injective
    let v:=fun H : AddSubgroup G => (H.index:ℤ)*trade P H
    have zero : v=fun _ => 0 := invert _ _ (fun S => by
      have eq:=congrArg (fun t : ℕ => (t:ℤ)) (all S); dsimp only [mark] at eq; push_cast at eq
      dsimp only [total,v]; simp only [ite_self,sum_const_zero]
      have sub : (∑ H, if S≤H then (H.index:ℤ)*trade P H else 0) =
          (∑ H, if S≤H then (H.index:ℤ)*(U H:ℤ) else 0) -
          (∑ H, if S≤H then (H.index:ℤ)*(V H:ℤ) else 0) := by
        rw [←sum_sub_distrib]; apply sum_congr rfl; intro H _
        by_cases e:S≤H <;> simp only [e,↓reduceIte,sub_self]
        rw [←mul_sub,Int.toNat_sub_toNat_neg]
      rw [sub]; linarith)
    have e:=congrFun zero P; dsimp only [v] at e; have pos:=unitTrade P
    have n : 0<(P.index:ℤ) := by exact_mod_cast (AddSubgroup.index_pos (H:=P))
    nlinarith
  refine ⟨common ⊥ non.symm,common,distinguish,?_⟩; intro a b same ne
  obtain ⟨z,eq⟩:=(rivals P a b).mp same
  have nonzero : z≠0 := by
    rintro rfl; have e : a=b := by funext i; have h:=eq i; omega
    exact ne (e ▸ rfl)
  have side (k : ℤ) (pos : 0<k) (x y : ℕ) (v : ℤ) (h : (x:ℤ)-y=k*v) :
      v.toNat≤x ∧ (-v).toNat≤y := by
    by_cases sign : 0≤v
    · have b:=Int.mul_le_mul_of_nonneg_right (show 1≤k by omega) sign; omega
    · have b:=Int.mul_le_mul_of_nonpos_right (show 1≤k by omega) (le_of_not_ge sign); omega
  rcases lt_or_gt_of_ne nonzero with neg|pos
  · right; intro H; exact side (-z) (by omega) _ _ _ (by linarith only [eq H])
  · left; exact fun H => side z pos _ _ _ (eq H)


/-- **Every abelian action has an actual orbit inventory for its same-start return readings.**
On a finite state roster let a finite abelian group act by reversible instructions. There is
one natural multiplicity for each stabilizer type such that for every subgroup its observed
mark is exactly the number of starting states fixed by all the subgroup's elements at once.
It is not a product of counts obtained by drawing a separate start for each instruction.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic letter actions. The state inventory is local. Proved here. -/
theorem inventory (G X : Type*) [AddCommGroup G] [Fintype G] [Finite X] [AddAction G X] :
    ∃ c : AddSubgroup G → ℕ, ∀ P, mark c P = Nat.card {x : X // ∀ g∈P,g +ᵥ x=x} := by
  classical
  let _:=Fintype.ofInjective (fun H : AddSubgroup G => (H : Set G)) SetLike.coe_injective
  let _:=Fintype.ofFinite X
  let O:=AddAction.orbitRel.Quotient G X; let _:=Fintype.ofFinite O
  let f:=fun x : X => (Quotient.mk (AddAction.orbitRel G X) x : O)
  let H:=fun o : O => AddAction.stabilizer G o.out
  let C:=fun h : AddSubgroup G => (univ.filter (fun o => H o=h)).card
  have belong (o : O) (x : X) : f x=o ↔ x∈AddAction.orbit G o.out := by
    change Quotient.mk _ x=o ↔ _; have id : Quotient.mk _ o.out=o := Quotient.out_eq o
    exact ⟨fun e => Quotient.exact (e.trans id.symm),fun h => (Quotient.sound h).trans id⟩
  have fix {o : O} {x : X} (same : f x=o) : AddAction.stabilizer G x=H o := by
    obtain ⟨h,rfl⟩:=AddAction.mem_orbit_iff.mp ((belong o x).mp same)
    ext g; simp only [H,AddAction.mem_stabilizer_iff]
    rw [←add_vadd,add_comm g h,add_vadd]; exact (AddAction.toPerm h).injective.eq_iff
  have number (o : O) : (univ.filter (fun x => f x=o)).card=(H o).index := by
    rw [←Fintype.card_subtype,←Nat.card_eq_fintype_card,AddSubgroup.index_eq_card]
    exact Nat.card_congr ((Equiv.subtypeEquivRight (belong o)).trans
      (AddAction.orbitEquivQuotientStabilizer G o.out))
  refine ⟨C,?_⟩; intro P
  let cost:=fun h : AddSubgroup G => if P≤h then h.index else 0
  have agg : mark C P=∑ o,cost (H o) := by
    unfold mark; rw [←sum_fiberwise (s:=univ) H (fun o => cost (H o))]
    apply sum_congr rfl; intro h _
    have eq:=sum_congr (s₁:=univ.filter (fun o => H o=h)) rfl
      (fun o m => congrArg cost (mem_filter.mp m).2)
    rw [eq,sum_const]; dsimp only [C,cost]; split_ifs <;> simp [mul_comm]
  rw [agg,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have indicator (S : Finset X) (p : X → Prop) [DecidablePred p] :
      (S.filter p).card=∑ x∈S,if p x then 1 else 0 := by simp
  rw [indicator,←sum_fiberwise (s:=univ) f (fun x : X => if ∀ g∈P,g +ᵥ x=x then (1:ℕ) else 0)]
  apply sum_congr rfl; intro o _
  have convert (x : X) (h : f x=o) : (∀ g∈P,g +ᵥ x=x) ↔ P≤H o := by
    change P≤AddAction.stabilizer G x ↔ _; rw [fix h]
  let S:=univ.filter (fun x => f x=o)
  have eq : (∑ x∈S, if ∀ g∈P,g +ᵥ x=x then 1 else 0)=∑ _∈S,if P≤H o then 1 else 0 := by
    apply sum_congr rfl; intro x m; by_cases yes : P≤H o
    · exact (ite_eq_left ((convert x (mem_filter.mp m).2).mpr yes)).trans (ite_eq_left yes).symm
    · exact (ite_eq_right (fun k => yes ((convert x (mem_filter.mp m).2).mp k))).trans
        (ite_eq_right yes).symm
  rw [eq,sum_const]; by_cases p : P≤H o <;> simp [cost,p,S,number]

/-- **Both sides of any nonnegative orbit inventory are implementable by real translations.**
For a finite abelian switch group and any natural orbit multiplicities, make a tagged copy
of the coset space for each orbit. There are clock-independent state transitions for every
group input: zero acts as identity and addition composes the transitions. At every subgroup
the exact shared-start return count is the prescribed inventory mark. In particular the
positive and negative trades are honest state banks without negative or fractional copies.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies state-machine runs. The coset-bank realization is local. Proved here. -/
theorem realize {G : Type*} [AddCommGroup G] [Fintype G] (c : AddSubgroup G → ℕ) :
    let X:=Σ h : AddSubgroup G, Fin (c h) × (G ⧸ h)
    ∃ δ : G → X → X, (∀ x,δ 0 x=x) ∧ (∀ g h x,δ (g+h) x=δ g (δ h x)) ∧
      ∀ P, Nat.card {x : X // ∀ g∈P, δ g x=x}=mark c P := by
  classical
  let _:=Fintype.ofInjective (fun H : AddSubgroup G => (H : Set G)) SetLike.coe_injective
  intro X; let _ (h : AddSubgroup G) := Fintype.ofFinite (G ⧸ h)
  let _ : Fintype X := Sigma.instFintype
  let δ:=fun (g : G) (x : X) => (⟨x.1,x.2.1,((g : G ⧸ x.1)+x.2.2)⟩ : X)
  have eq (g : G) (x : X) : δ g x=x ↔ g∈x.1 := by
    obtain ⟨h,i,q⟩:=x
    change (Sigma.mk h (i,((g:G ⧸ h)+q)) : X)=⟨h,i,q⟩ ↔ _
    simp [QuotientAddGroup.eq_zero_iff]
  refine ⟨δ,?_,?_,?_⟩
  · rintro ⟨h,i,q⟩; simp [δ]
  · rintro g k ⟨h,i,q⟩; simp [δ,add_assoc]
  · intro P; rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    have cond (x : X) : (∀ g∈P,δ g x=x) ↔ P≤x.1 := ⟨fun h g m => (eq g x).mp (h g m),
      fun h g m => (eq g x).mpr (h m)⟩
    have indicator (S : Finset X) (p : X → Prop) [DecidablePred p] :
        (S.filter p).card=∑ x∈S,if p x then 1 else 0 := by simp
    rw [indicator]; simp_rw [cond]; change (∑ x : (Σ h : AddSubgroup G, Fin (c h) × (G ⧸ h)), _)=_
    rw [Fintype.sum_sigma]; unfold mark; apply sum_congr rfl; intro h _
    by_cases sub : P≤h <;>
      simp [sub,Fintype.card_prod,AddSubgroup.index_eq_card,Nat.card_eq_fintype_card,mul_comm]


/-- **Fewer than a full basis of simultaneous return tests lead to exactly the primitive trade.**
Consider $d$ named commuting involutions, so a word is represented by its binary parity vector.
Two orbit inventories give the same common-start counts for all batches of fewer than $d$
distinct parity vectors exactly when they differ by an integral multiple of the full-group
trade. This includes the empty batch when $d$ is positive. A shorter list of independent words
cannot be replaced with separate starting states for its different words.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies input words. The bounded common-start probe classification is local. Proved here. -/
theorem batches (d : ℕ) (a b : AddSubgroup (Fin d → ZMod 2) → ℕ) :
    (∀ Q : Finset (Fin d → ZMod 2), Q.card < d →
      mark a (Submodule.span (ZMod 2) (↑Q : Set (Fin d → ZMod 2))).toAddSubgroup =
      mark b (Submodule.span (ZMod 2) (↑Q : Set (Fin d → ZMod 2))).toAddSubgroup) ↔
    ∃ z : ℤ, ∀ H, (a H : ℤ) - b H = z * trade ⊤ H := by
  classical
  let G := Fin d → ZMod 2
  rw [←rivals]; constructor
  · intro test H ne; let V := (AddSubgroup.toZModSubmodule 2) H
    have proper : V ≠ ⊤ := fun eq => ne ((AddSubgroup.toZModSubmodule 2).injective
      (eq.trans (AddSubgroup.toZModSubmodule 2).map_top.symm))
    let B := Module.finBasis (ZMod 2) V
    let Q := univ.image (fun i => V.subtype (B i))
    have shape : (↑Q : Set G) = V.subtype '' Set.range B := by
      ext x; simp [Q]
    have full : Submodule.span (ZMod 2) (↑Q : Set G) = V := by
      rw [shape,Submodule.span_image,B.span_eq,Submodule.map_subtype_top]
    have bound : Q.card ≤ Module.finrank (ZMod 2) V := by
      simpa only [card_univ,Fintype.card_fin] using
        (card_image_le (s:=univ) (f:=fun i => V.subtype (B i)))
    have low : Q.card < d := by simpa [G] using bound.trans_lt (Submodule.finrank_lt proper)
    have obs := test Q low; rw [full] at obs; exact obs
  · intro test Q low; apply test; intro eq
    let V := Submodule.span (ZMod 2) (↑Q : Set G)
    have all : V = ⊤ := Submodule.toAddSubgroup_injective eq
    have le := finrank_span_le_card (R:=ZMod 2) (↑Q : Set G)
    change Module.finrank (ZMod 2) V ≤ _ at le; rw [all,finrank_top] at le
    simp [G,show ¬d ≤ Q.card from Nat.not_le_of_gt low] at le


/-- **Separated-start continuations exclude only the immediately preceding starting state.**
Each word has a finite set of successful starts. Given the previous start and the remaining
word list, count the successive successful choices for which neighboring starts differ.
Nonadjacent probes may reuse a state, and the list with no remaining word has one completion.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic word runs. The separated-start protocol is local. Defined here. -/
def ways {X : Type*} [DecidableEq X] : List (Finset X) → X → ℕ
  | [], _ => 1
  | A :: l, x => ∑ y ∈ A.erase x, ways l y
private def paths {X : Type*} [DecidableEq X] (A : Finset X) (l : List (Finset X)) : ℤ :=
  ∑ x ∈ A, (ways l x : ℤ)
private theorem peel {X : Type*} [DecidableEq X] (A B : Finset X) (l : List (Finset X)) :
    paths A (B :: l) = A.card * paths B l - paths (A ∩ B) l := by
  classical
  have step x : (ways (B :: l) x : ℤ) = paths B l - if x ∈ B then (ways l x : ℤ) else 0 := by
    by_cases h : x ∈ B
    · simp [ways,paths,h]
    · simp [ways,paths,h]
  dsimp only [paths]; simp_rw [step]; rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←sum_filter]
  congr 2

/-- **Separated-start readings recover the last common-start signal with its exact sign.**
On two finite banks, label each word with its pair of successful-start sets. Suppose the two
banks agree on every proper prefix's common-start count and on the separated-start count of
every nonempty proper suffix. Then their separated-start count difference for the full list
is the full common-start difference times the parity sign of the number of words after the
first. Thus an observer can distinguish the primitive rivals without ever applying even two
consecutive probes to the same start. No name matching between banks is needed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies state runs. The protocol identity is local. Proved here. -/
theorem separated {X Y : Type*} [DecidableEq X] [DecidableEq Y] (A : Finset X) (B : Finset Y)
    (l : List (Finset X × Finset Y))
    (pre : ∀ k < l.length, ((l.take k).foldl (fun S p => S ∩ p.1) A).card =
      ((l.take k).foldl (fun S p => S ∩ p.2) B).card)
    (post : ∀ k p s, l.drop k = p :: s →
      (∑ x ∈ p.1, ways (s.map Prod.fst) x) = ∑ y ∈ p.2, ways (s.map Prod.snd) y) :
    (∑ x ∈ A, (ways (l.map Prod.fst) x : ℤ)) - (∑ y ∈ B, (ways (l.map Prod.snd) y : ℤ)) =
      (-1 : ℤ)^l.length * (((l.foldl (fun S p => S ∩ p.1) A).card : ℤ) -
        (l.foldl (fun S p => S ∩ p.2) B).card) := by
  induction l generalizing A B with
  | nil => simp [ways]
  | cons p s ih =>
    have same : A.card = B.card := pre 0 (by simp)
    have tail : paths p.1 (s.map Prod.fst) = paths p.2 (s.map Prod.snd) := by
      dsimp only [paths]; exact_mod_cast post 0 p s rfl
    have next := ih (A ∩ p.1) (B ∩ p.2) (fun k h => pre (k+1) (by simpa using h))
      (fun k q t eq => post (k+1) q t eq)
    change paths A (p.1 :: s.map Prod.fst) - paths B (p.2 :: s.map Prod.snd) = _
    rw [peel,peel,same,tail]; simp only [List.length_cons,List.foldl_cons,pow_succ]
    dsimp only [paths] at *; linear_combination -next

end JointReturns
