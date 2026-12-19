/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import MathlibExt.AlgebraicGeometry.EllipticCurve.GaloisRepresentation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SevenLines
open Matrix
public abbrev M := Matrix (Fin 2) (Fin 2) (ZMod 7)
public abbrev GroupAt := Mˣ
@[expose] public local instance prime : Fact (Nat.Prime 7) := ⟨by decide⟩
private def unit (x y : M) (e : x * y = 1 ∧ y * x = 1) : GroupAt := ⟨x, y, e.1, e.2⟩
private def a := unit !![2,0;0,4] !![4,0;0,2] (by decide +kernel)
private def b := unit !![0,2;1,0] !![0,1;4,0] (by decide +kernel)
private def gs : Fin 2→GroupAt := ![a,b]
/-- The exceptional image for the chosen basis at seven. -/
public def H := Subgroup.closure (Set.range gs)
private def tab (i : Fin 18) := a^(i.val%3)*b^(i.val/3)
private lemma tabMem (i : Fin 18) : tab i∈H := H.mul_mem
  (H.pow_mem (Subgroup.subset_closure (show a∈Set.range gs from ⟨0,rfl⟩)) _)
  (H.pow_mem (Subgroup.subset_closure (show b∈Set.range gs from ⟨1,rfl⟩)) _)
private lemma normal : (H:Set GroupAt)=Set.range tab := by
  ext g; constructor
  · intro h; have mem : g∈Submonoid.closure (Set.range gs) :=
      Subgroup.closure_toSubmonoid_of_finite (s:=Set.range gs) ▸ h
    clear h; induction mem using Submonoid.closure_induction_right with
    | one => exact ⟨0,by decide +kernel⟩
    | mul_right x _ y hy ih =>
      obtain ⟨j,rfl⟩ := hy; obtain ⟨i,rfl⟩ := ih
      exact (by decide +kernel : ∀ (i : Fin 18) (j : Fin 2),∃ k,tab k=tab i*gs j) i j
  · rintro ⟨i,rfl⟩; exact tabMem i
private lemma ordH : Nat.card H=18 := by
  change Nat.card (H:Set GroupAt)=18
  rw [normal,Nat.card_range_of_injective (by decide +kernel : Function.Injective tab),Nat.card_fin]
private noncomputable def enum : Fin 18 ≃ H := Equiv.ofBijective (fun i => ⟨tab i,tabMem i⟩) ⟨
  fun _ _ h => (by decide +kernel : Function.Injective tab) (congrArg Subtype.val h),by
    intro g; have hg : g.val∈(H:Set GroupAt) := g.prop; rw [normal] at hg; obtain ⟨i,e⟩ := hg
    exact ⟨i,Subtype.ext e⟩⟩
private noncomputable local instance subFin : Fintype H := Fintype.ofEquiv (Fin 18) enum
/-- Slopes, including the vertical torsion line. -/
public abbrev Line := Option (ZMod 7)
/-- Action of the invertible matrix on a slope in the projective line. -/
public def act (g : GroupAt) (l : Line) : Line :=
  let v : ZMod 7 × ZMod 7 := l.elim (0,1) (fun z => (1,z))
  let x := g.val 0 0*v.1+g.val 0 1*v.2
  let y := g.val 1 0*v.1+g.val 1 1*v.2
  if x=0 then none else some (y/x)
/-- The orbit of a cyclic subgroup of order seven. -/
public def orbit (l : Line) := Set.range (fun g : H => act g.val l)
/-- Number of cyclic subgroups preserved by a matrix. -/
public def fixes (g : GroupAt) := (Finset.univ.filter (fun l : Line => act g l=l)).card
private def os (l : Line) := Finset.univ.image (fun i : Fin 18 => act (tab i) l)
private lemma setOrb (l : Line) : orbit l=(os l:Set Line) := by
  ext z; simp only [orbit,os,Set.mem_range,Finset.mem_coe,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨enum.symm g,congrArg (fun g : H => act g.val l) (enum.apply_symm_apply g)⟩
  · rintro ⟨i,rfl⟩; exact ⟨enum i,rfl⟩
private def profile (k : ℕ) := {g : H // fixes g.val=k}
private lemma enumVal (i : Fin 18) : (enum i).val=tab i := rfl
private lemma prof (k : ℕ) : Nat.card (profile k)=(Finset.univ.filter (fun i => fixes
    (tab i)=k)).card := by
  let e := enum.subtypeEquiv (p:=fun i => fixes (tab i)=k) (q:=fun g => fixes g.val=k) (fun i => by
      rw [enumVal])
  unfold profile; rw [←Nat.card_congr e]; simp [Nat.card_eq_fintype_card,Fintype.card_subtype]
private lemma orbitData : (∀ l,l∈orbit (some 0) ∨ l∈orbit (some 1) ∨ l∈orbit (some 3)) ∧
    (orbit (some 0)).ncard=2 ∧ (orbit (some 1)).ncard=3 ∧ (orbit (some 3)).ncard=3 := by
  simp only [setOrb,Set.ncard_coe_finset,Finset.mem_coe]; decide +kernel
private lemma fixedData : (∀ g∈H,∃ l,act g l=l) ∧ (¬∃ l,∀ g∈H,act g l=l) := by
  constructor
  · intro g hg; change g∈(H:Set GroupAt) at hg; rw [normal] at hg; obtain ⟨i,rfl⟩ := hg
    exact (by decide +kernel : ∀ i : Fin 18,∃ l,act (tab i) l=l) i
  · rintro ⟨l,h⟩; have no := (by decide +kernel : ∀ l : Line,∃ i : Fin 18,act (tab i) l≠l) l
    obtain ⟨i,k⟩ := no; exact k (h _ (tabMem i))
/-- The rational elliptic curve with exceptional seven-isogeny behavior. -/
@[expose] public def E : WeierstrassCurve ℚ := ⟨0,0,0,-42875,-3246250⟩
/-- Good-reduction trace, counting the two ordinates above each abscissa separately. -/
public def trace (p : ℕ) [NeZero p] : ℤ := (p:ℤ) - ∑ x : ZMod p,
  ((Finset.univ.filter (fun y : ZMod p => y^2=x^3-42875*x-3246250)).card:ℤ)
private lemma countTrace : trace 211=16 ∧ trace 239= -5 ∧ trace 337= -5 := by decide +kernel

/-- The image after adjoining scalar negation. -/
public def plusH : Subgroup GroupAt where
  carrier := {g | g∈H ∨ -g∈H}
  one_mem' := Or.inl H.one_mem
  mul_mem' := by
    rintro x y (hx|hx) (hy|hy)
    · exact Or.inl (H.mul_mem hx hy)
    · exact Or.inr (by simpa only [mul_neg] using H.mul_mem hx hy)
    · exact Or.inr (by simpa only [neg_mul] using H.mul_mem hx hy)
    · exact Or.inl (by simpa only [neg_mul_neg] using H.mul_mem hx hy)
  inv_mem' := by
    rintro x (hx|hx)
    · exact Or.inl (H.inv_mem hx)
    · exact Or.inr (by simpa using H.inv_mem hx)
private def plusTab (i : Fin 36) := if i.val<18 then tab ⟨i.val%18,by omega⟩ else -tab
    ⟨i.val%18,by omega⟩
private lemma signed : (plusH:Set GroupAt)=Set.range plusTab := by
  ext g; change (g∈(H:Set GroupAt) ∨ -g∈(H:Set GroupAt)) ↔ _; rw [normal]; constructor
  · rintro (⟨i,rfl⟩|⟨i,h⟩)
    · exact ⟨⟨i.val,by omega⟩,by simp [plusTab,i.isLt,Nat.mod_eq_of_lt i.isLt]⟩
    · refine ⟨⟨18+i.val,by omega⟩,?_⟩; simp [plusTab,Nat.mod_eq_of_lt i.isLt,h]
  · rintro ⟨i,rfl⟩; unfold plusTab; split
    · exact Or.inl ⟨_,rfl⟩
    · right; simp only [neg_neg]; exact ⟨_,rfl⟩
private lemma plusSize : Nat.card plusH=36 := by
  change Nat.card (plusH:Set GroupAt)=36
  rw [signed,Nat.card_range_of_injective (by decide +kernel : Function.Injective plusTab),
    Nat.card_fin]
private lemma indexH : H.index=112 := by
  have c := H.index_mul_card; rw [ordH] at c; have a : Nat.card GroupAt=2016 := by
    rw [Matrix.card_GL_field (𝔽:=ZMod 7) 2,ZMod.card,Fin.prod_univ_two]; decide
  rw [a] at c; omega
private lemma projective : (Set.range (fun g : H => act g.val)).ncard=6 ∧
    (Set.range (fun g : plusH => act g.val))=Set.range (fun g : H => act g.val) := by
  have rep := fun {S : Subgroup GroupAt} {n : ℕ} {f : Fin n→GroupAt} (e :
    (S:Set GroupAt)=Set.range f) =>
    show Set.range (fun g : S => act g.val)=((Finset.univ.image (fun i => act (f i))):Set
      (Line→Line)) from by
      ext v; simp only [Set.mem_range,Finset.mem_coe,Finset.mem_image,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨g,rfl⟩; have mem : g.val∈(S:Set GroupAt) := g.prop; rw [e] at mem
        obtain ⟨i,h⟩ := mem; exact ⟨i,congrArg act h⟩
      · rintro ⟨i,rfl⟩; have mem : f i∈(S:Set GroupAt) := by rw [e]; exact ⟨i,rfl⟩
        exact ⟨⟨_,mem⟩,rfl⟩
  rw [rep normal,rep signed,Set.ncard_coe_finset,Finset.coe_inj]; decide +kernel
/-- The signed squarefree divisors of 70. -/
@[expose] public def twists : List ℤ := [1,-1,2,-2,5,-5,7,-7,10,-10,14,-14,35,-35,70,-70]
/-- Residue-square test at each of the three good primes. -/
public def passes (d : ℤ) := (∃ v : ZMod 211,v^2=d) ∧ (∃ v : ZMod 239,v^2=d) ∧
  (∃ v : ZMod 337,v^2=d)
private lemma sieve (d : ℤ) (h : d ∈ twists) : passes d ↔ d = 1 ∨ d = -7 := by
  unfold twists at h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold passes <;> decide +kernel
/-- The split-normalizer modular map at level seven. -/
public def jMap (x : ℚ) :=
    x*(x+1)^3*(x^2-5*x+1)^3*(x^2-5*x+8)^3*(x^4-5*x^3+8*x^2-7*x+7)^3/(x^3-4*x^2+3*x+1)^7
/-- Finite counts for the exceptional projective action. -/
public def Profile := (∀ l,l∈orbit (some 0) ∨ l∈orbit (some 1) ∨ l∈orbit (some 3)) ∧
  (orbit (some 0)).ncard=2 ∧ (orbit (some 1)).ncard=3 ∧ (orbit (some 3)).ncard=3 ∧
  Nat.card {g : H // fixes g.val=2}=15 ∧ Nat.card {g : H // fixes g.val=8}=3
private lemma data : Profile := ⟨orbitData.1,orbitData.2.1,orbitData.2.2.1,orbitData.2.2.2,
  by change Nat.card (profile 2)=15; rw [prof]; decide +kernel,
  by change Nat.card (profile 8)=3; rw [prof]; decide +kernel⟩
/-- Transport of the actual seven-torsion action to a chosen basis. -/
public def Actual (r : Field.absoluteGaloisGroup ℚ →* GroupAt) :=
    ∃ e : torsionPts E 7 ≃ₗ[ZMod 7] (Fin 2→ZMod 7),
  ∀ σ v,e (galLinearMap E 7 σ v)=(r σ).val.mulVec (e v)
end SevenLines
open SevenLines

/-- **Seven-isogenies fixed one Frobenius at a time.**
For E: y²=x³−42875x−3246250 the j-invariant is 2268945/128. In a suitable basis the
classified mod-seven image is generated by $\begin{pmatrix}2&0\\0&4\end{pmatrix}$ and
$\begin{pmatrix}0&2\\1&0\end{pmatrix}$. It has order 18 and index 112. Its projective
image has order 6, and adjoining −I doubles the linear order without changing the action on lines.
Of the 18 matrices, 15 preserve exactly two of the eight lines and three preserve all eight.
The line orbits have lengths 2,3,3. Thus every good Frobenius away from 7 preserves a cyclic
order-seven subgroup, but there is no such subgroup invariant under the entire Galois group.

The traces at 211,239,337 are 16,−5,−5. Only 1 and −7 among the signed squarefree divisors
of 70 are squares at all three primes. The quartic −7y²=x⁴−10x³+27x²−10x−27 has the two points
(5/2,±1/4) mapping to the same j. No distribution theorem for primes is used.

Source: D. Zywina, *On the possible images of the mod ℓ representations associated to elliptic
curves over ℚ*, [Theorem 1.5, pp. 5–6](https://arxiv.org/pdf/1508.07660#page=5),
[§4.4, pp. 23–24](https://arxiv.org/pdf/1508.07660#page=23) and
[§5.3.1, pp. 33–34](https://arxiv.org/pdf/1508.07660#page=33). The image identification
is an input; the orbit counts and the three finite-field tests are derived from the equations. -/
public theorem seven_isogenies_fixed_one_frobenius_at_a_time
    (r : Field.absoluteGaloisGroup ℚ →* GroupAt) (_basis : Actual r) (image : r.range = H) :
    Nat.card r.range=18 ∧ r.range.index=112 ∧ Nat.card plusH=36 ∧ Profile ∧
    (Set.range (fun g : H => act g.val)).ncard=6 ∧
    (Set.range (fun g : plusH => act g.val))=Set.range (fun g : H => act g.val) ∧
    (∀ σ,∃ l,act (r σ) l=l) ∧ (¬∃ l,∀ σ,act (r σ) l=l) ∧
    E.c₄^3/E.Δ=2268945/128 ∧ trace 211=16 ∧ trace 239= -5 ∧ trace 337= -5 ∧
    (∀ d∈twists,passes d ↔ d=1 ∨ d= -7) ∧ jMap (5/2)=2268945/128 ∧
    (∀ y : ℚ,-7*y^2=(5/2:ℚ)^4-10*(5/2:ℚ)^3+27*(5/2:ℚ)^2-10*(5/2:ℚ)-27 ↔ y=1/4 ∨ y= -1/4) := by
  rw [image]; refine ⟨ordH,indexH,plusSize,data,projective.1,projective.2,?_,?_,by decide +kernel,
    countTrace.1,countTrace.2.1,countTrace.2.2,sieve,by decide +kernel,?_⟩
  · intro σ; apply fixedData.1; rw [←image]; exact ⟨_,rfl⟩
  · rintro ⟨l,h⟩; apply fixedData.2; refine ⟨l,?_⟩; intro g hg; rw [←image] at hg
    obtain ⟨σ,rfl⟩ := hg; exact h σ
  · intro y; constructor
    · intro e; have z : (y-1/4)*(y+1/4)=0 := by nlinarith
      rcases mul_eq_zero.mp z with k|k
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (rfl|rfl) <;> norm_num
end MetaMathlibExt
