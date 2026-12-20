/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.OrderOfConductor
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.LinearAlgebra.Basis.Flag
public import Mathlib.Order.Preorder.Chain
import Mathlib.Tactic

/-! # Ideals and composition flags in a prime-conductor fiber -/

namespace MetaMathlibExt
open NumberField Ideal
open scoped NumberField
private abbrev V (p n : ℕ) := Fin n → ZMod p
private abbrev D (p n : ℕ) := TrivSqZeroExt (ZMod p) (V p n)
section Fiber
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (p : ℕ) [Fact p.Prime]
private abbrev O := orderOfConductor K p
private def par (m : ℤ) (w : 𝓞 K) : O (K := K) p :=
  ⟨m+p*(w:K),m,w,w.property,rfl⟩
omit [Fact p.Prime] in
private lemma existsPar (z : O (K := K) p) : ∃ m w, z=par p m w := by
  obtain ⟨m,w,H,E⟩ := z.property; exact ⟨m,⟨w,H⟩,Subtype.ext E⟩
private noncomputable abbrev val (B : Module.Basis (Fin (n + 1)) ℤ (𝓞 K))
    (m : ℤ) (w : 𝓞 K) : D p n :=
  ⟨(m:ZMod p),fun i ↦ (B.equivFun w i.succ:ZMod p)⟩
private lemma same (B : Module.Basis (Fin (n + 1)) ℤ (𝓞 K)) (B0 : B 0 = 1)
    (m t : ℤ) (u w : 𝓞 K) (H : par p m u = par p t w) : val p B m u=val p B t w := by
  have Z : m • B 0+(p:ℤ) • u=t • B 0+(p:ℤ) • w := by
    rw [B0]; apply (IsFractionRing.injective (𝓞 K) K)
    simpa only [zsmul_eq_mul,mul_one,map_add,map_mul,map_intCast,Int.cast_natCast,
      RingOfIntegers.coe_eq_algebraMap] using! congrArg Subtype.val H
  have M := congrArg B.equivFun Z
  simp only [map_add,map_smul] at M
  have L (i : Fin (n + 1)) := congrFun M i
  simp only [Pi.add_apply,Pi.smul_apply,Module.Basis.equivFun_apply,Module.Basis.repr_self,
    Finsupp.single_apply] at L
  apply TrivSqZeroExt.ext
  · have G := L 0; simp only [ite_true,zsmul_eq_mul,mul_one] at G
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr
    change m+(p:ℤ)*B.repr u 0=t+p*B.repr w 0 at G
    exact ⟨B.repr u 0-B.repr w 0,by linear_combination -G⟩
  · funext i; have G := L i.succ
    simp only [Ne.symm (Fin.succ_ne_zero i),
      ite_false,smul_zero,zero_add,zsmul_eq_mul] at G
    exact congrArg (Int.cast : ℤ → ZMod p) (mul_left_cancel₀ (by
      exact_mod_cast (Fact.out : p.Prime).ne_zero : (p:ℤ)≠0) G)
private noncomputable def fiberMap (B : Module.Basis (Fin (n + 1)) ℤ (𝓞 K)) (B0 : B 0 = 1) :
    O (K := K) p →+* D p n := by
  choose m w h using existsPar (K := K) p
  let g (z : O (K := K) p) := val p B (m z) (w z)
  have G (i : ℤ) (v : 𝓞 K) : g (par p i v)=val p B i v :=
    same p B B0 _ _ _ _ (h _).symm
  refine { toFun := g
           map_one' := ?_
           map_zero' := ?_
           map_add' := ?_
           map_mul' := ?_ }
  · rw [show (1 : O (K := K) p)=par p 1 0 by apply Subtype.ext; simp [par],G]
    apply TrivSqZeroExt.ext; · exact Int.cast_one
    funext i; change (B.equivFun 0 i.succ:ZMod p)=0; simp
  · intro a b; obtain ⟨i,u,rfl⟩ := existsPar p a; obtain ⟨j,v,rfl⟩ := existsPar p b
    have P : par p i u*par p j v=par p (i*j) (i • v+j • u+(p:ℤ) • (u*v)) := by
      apply Subtype.ext; dsimp [par]; simp only [zsmul_eq_mul,RingOfIntegers.coe_eq_algebraMap,
        map_add,map_mul,map_intCast,map_natCast,Int.cast_natCast,Int.cast_mul]; ring
    rw [P,G,G,G]; apply TrivSqZeroExt.ext; · exact Int.cast_mul ..
    funext l; change (B.equivFun _ l.succ:ZMod p)=(i:ZMod p)*B.equivFun v l.succ+
      (B.equivFun u l.succ:ZMod p)*j
    rw [map_add,map_add,map_smul,map_smul,map_smul]
    simp only [Pi.add_apply,Pi.smul_apply]; simp only [zsmul_eq_mul,Int.cast_add,Int.cast_mul,
      Int.cast_id,Int.cast_natCast,ZMod.natCast_self,zero_mul,add_zero]; ring
  · rw [show (0 : O (K := K) p)=par p 0 0 by apply Subtype.ext; simp [par],G]
    apply TrivSqZeroExt.ext; · exact Int.cast_zero
    funext i; change (B.equivFun 0 i.succ:ZMod p)=0; simp
  · intro a b; obtain ⟨i,u,rfl⟩ := existsPar p a; obtain ⟨j,v,rfl⟩ := existsPar p b
    have P : par p i u+par p j v=par p (i+j) (u+v) := by
      apply Subtype.ext; dsimp [par]; push_cast; ring
    rw [P,G,G,G]
    apply TrivSqZeroExt.ext; · exact Int.cast_add ..
    funext l; change (B.equivFun (u+v) l.succ:ZMod p)=B.equivFun u l.succ+B.equivFun v l.succ
    simp
private lemma fiberMap_val (B : Module.Basis (Fin (n + 1)) ℤ (𝓞 K)) (B0 : B 0 = 1)
    (m : ℤ) (w : 𝓞 K) : fiberMap p B B0 (par p m w)=val p B m w := by
  apply same p B B0; exact ((existsPar p (par p m w)).choose_spec.choose_spec).symm
private lemma fiber (B : Module.Basis (Fin (n + 1)) ℤ (𝓞 K)) (B0 : B 0 = 1) :
    ∃ e : O (K := K) p ⧸ span {(p:O (K := K) p)} ≃+* D p n,
      ∀ m w, e (Ideal.Quotient.mk _ (par p m w))=val p B m w := by
  let f := fiberMap p B B0
  have fval (m : ℤ) (w : 𝓞 K) : f (par p m w)=val p B m w := fiberMap_val p B B0 m w
  have sur : Function.Surjective f := by
    rintro ⟨s,y⟩; let w := B.equivFun.symm (Fin.cons (0:ℤ) fun j ↦ ((y j).val:ℤ))
    refine ⟨par p s.val w,?_⟩; rw [fval]; apply TrivSqZeroExt.ext
    · change (((s.val:ℕ):ℤ):ZMod p)=s; simp
    · funext j; change (B.equivFun w j.succ:ZMod p) = y j
      rw [show B.equivFun w=_ from B.equivFun.apply_symm_apply _,Fin.cons_succ]; simp
  have ker : span {(p:O (K := K) p)}=RingHom.ker f := by
    apply le_antisymm ((span_singleton_le_iff_mem _).mpr ?_) ?_
    · change f p=0; rw [map_natCast]; apply TrivSqZeroExt.ext <;> simp
    · intro x H; obtain ⟨m,w,rfl⟩ := existsPar p x; change f _=0 at H; rw [fval] at H
      have m0 : (m:ZMod p)=0 := congrArg TrivSqZeroExt.fst H
      obtain ⟨l,L⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp m0
      have U (i : Fin n) : ∃ k : ℤ, B.equivFun w i.succ=p*k := by
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrFun (congrArg TrivSqZeroExt.snd H) i)
      choose k hk using U
      let s := B.equivFun.symm (Fin.cons (0:ℤ) k); let j := B.equivFun w 0
      have W : w=j • B 0+(p:ℤ) • s := by
        apply B.equivFun.injective; rw [map_add,map_smul,map_smul]
        have S : B.equivFun s=Fin.cons (0:ℤ) k := B.equivFun.apply_symm_apply _
        funext i; rw [S]; refine Fin.cases ?_ (fun t ↦ ?_) i
        · change B.equivFun w 0=j • B.equivFun (B 0) 0+(p:ℤ) • (0:ℤ)
          simp [Module.Basis.equivFun_apply,j]
        · change B.equivFun w t.succ=j • B.equivFun (B 0) t.succ+(p:ℤ) • k t
          rw [show B.equivFun (B 0) t.succ=0 by simp [Ne.symm (Fin.succ_ne_zero t)]]
          simpa only [smul_zero,zero_add,zsmul_eq_mul,Int.cast_id] using hk t
      apply mem_span_singleton.mpr; refine ⟨par p (l+j) s,?_⟩; apply Subtype.ext
      rw [B0,zsmul_eq_mul,zsmul_eq_mul,mul_one] at W
      dsimp [par]; rw [L,W]; simp only [RingOfIntegers.coe_eq_algebraMap,map_mul,map_add,
        map_intCast,map_natCast,Int.cast_add,Int.cast_natCast,Int.cast_mul]; ring
  rw [ker]; exact ⟨RingHom.quotientKerEquivOfSurjective sur,fval⟩
end Fiber

section Ideals
variable {p n : ℕ} [Fact p.Prime]
private abbrev W (p n : ℕ) := Submodule (ZMod p) (V p n)
private def inside (U : W p n) : Ideal (D p n) where
  carrier := {x | x.fst=0 ∧ x.snd∈U}
  zero_mem' := ⟨rfl,U.zero_mem⟩
  add_mem' := fun ⟨h,H⟩ ⟨j,J⟩ ↦ ⟨by simp [h,j],U.add_mem H J⟩
  smul_mem' r x hx := by
    obtain ⟨h,H⟩ := hx
    change (r*x).fst=0 ∧ (r*x).snd∈U
    rw [TrivSqZeroExt.fst_mul,TrivSqZeroExt.snd_mul,h,op_smul_eq_smul,zero_smul,add_zero,mul_zero]
    exact ⟨rfl,U.smul_mem _ H⟩
private def subspace (I : Ideal (D p n)) : W p n where
  carrier := {v | TrivSqZeroExt.inr v ∈ I}
  zero_mem' := by change TrivSqZeroExt.inr 0 ∈ I; simp
  add_mem' := fun {x y} hx hy ↦ by
    change TrivSqZeroExt.inr (x+y)∈I; rw [TrivSqZeroExt.inr_add]; exact I.add_mem hx hy
  smul_mem' s x h := by
    change TrivSqZeroExt.inr (s • x)∈I; rw [← TrivSqZeroExt.inl_mul_inr]; exact I.mul_mem_left _ h
private lemma proper (U : W p n) : inside U ≠ ⊤ := by
  intro h; have A : (1 : D p n)∈inside U := h ▸ Submodule.mem_top
  exact one_ne_zero A.1
private lemma back (I : Ideal (D p n)) (h : I ≠ ⊤) : inside (subspace I)=I := by
  ext x; change (x.fst=0 ∧ TrivSqZeroExt.inr x.snd∈I) ↔ x∈I
  have E (z : x.fst=0) : TrivSqZeroExt.inr x.snd=x := TrivSqZeroExt.ext z.symm rfl
  constructor
  · rintro ⟨z,m⟩; rwa [← E z]
  · intro m; have z : x.fst=0 := by
      by_contra q; exact h (I.eq_top_of_isUnit_mem m (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
        (isUnit_iff_ne_zero.mpr q)))
    exact ⟨z,E z ▸ m⟩
private noncomputable def lattice : WithTop (W p n) ≃o Ideal (D p n) := by
  classical
  let g : WithTop (W p n) → Ideal (D p n) := WithTop.recTopCoe ⊤ inside
  have ord (a b : WithTop (W p n)) : g a≤g b ↔ a≤b := by
    induction a using WithTop.recTopCoe <;> induction b using WithTop.recTopCoe
    · exact iff_of_true le_rfl le_rfl
    · rename_i U; change ⊤ ≤ inside U ↔ _; simp [proper]
    · exact iff_of_true le_top le_top
    · rename_i U V; rw [WithTop.coe_le_coe]; change inside U ≤ inside V ↔ U≤V
      exact ⟨fun H x X ↦ (H (show TrivSqZeroExt.inr x∈inside U from ⟨rfl,X⟩)).2,
        fun H _ X ↦ ⟨X.1,H X.2⟩⟩
  refine { toEquiv := Equiv.ofBijective g ⟨?_,?_⟩, map_rel_iff' := ord .. }
  · intro x y h; exact le_antisymm ((ord ..).mp h.le) ((ord ..).mp h.ge)
  · intro I; by_cases h : I=⊤
    · exact ⟨⊤,h.symm⟩
    · exact ⟨↑(subspace I),back I h⟩
end Ideals

private def flagOf {A : Type*} [PartialOrder A] (s : Set A)
    (closed : ∀ x, x ∈ s ↔ ∀ y ∈ s, x ≤ y ∨ y ≤ x) : Flag A := by
  refine ⟨s,fun x H y J _ ↦ (closed x).mp H y J,?_⟩
  intro u hu H; exact Set.Subset.antisymm H fun x X ↦ (closed x).mpr fun y Y ↦ hu.total X (H Y)
private def appendTop {A : Type*} [PartialOrder A] (s : Flag A) : Flag (WithTop A) := by
  let Q : WithTop A → Prop := WithTop.recTopCoe True fun x ↦ x∈s
  apply flagOf {x | Q x}; intro x; induction x using WithTop.recTopCoe
  · exact iff_of_true trivial (fun _ _ ↦ Or.inr le_top)
  · rename_i x; change x∈s ↔ ∀ y, Q y → (x:WithTop A)≤y ∨ y≤x
    rw [Flag.mem_iff_forall_le_or_ge]; constructor
    · intro H y; induction y using WithTop.recTopCoe
      · exact fun _ ↦ Or.inl le_top
      · exact fun h ↦ (H h).imp WithTop.coe_le_coe.mpr WithTop.coe_le_coe.mpr
    · intro H b h; exact (H b h).imp WithTop.coe_le_coe.mp WithTop.coe_le_coe.mp
private def removeTop {A : Type*} [PartialOrder A] (s : Flag (WithTop A)) : Flag A := by
  apply flagOf {a : A | (a:WithTop A)∈s}; intro x; constructor
  · intro h y H; exact (s.le_or_le h H).imp WithTop.coe_le_coe.mp WithTop.coe_le_coe.mp
  · intro h; apply Flag.mem_iff_forall_le_or_ge.mpr; intro b
    induction b using WithTop.recTopCoe
    · exact fun _ ↦ Or.inl le_top
    · exact fun H ↦ (h _ H).imp WithTop.coe_le_coe.mpr WithTop.coe_le_coe.mpr
private def flagsTop (A : Type*) [PartialOrder A] : Flag A ≃ Flag (WithTop A) where
  toFun := appendTop
  invFun := removeTop
  left_inv _ := Flag.ext rfl
  right_inv s := by
    apply Flag.ext; ext x; induction x using WithTop.recTopCoe
    · exact iff_of_true trivial s.top_mem
    · exact Iff.rfl


section Fano
private def point (j : Fin 8) : V 2 3 := ![(j.val%2 : ℕ),(j.val/2%2 : ℕ),(j.val/4%2 : ℕ)]
private def idx (v : V 2 3) : Fin 8 := ⟨(v 0).val+2*(v 1).val+4*(v 2).val,by
  have a := (v 0).val_lt; have b := (v 1).val_lt; have c := (v 2).val_lt; omega⟩
private def mask : Fin 16 → ℕ := ![1,3,5,9,17,33,65,129,15,51,195,85,165,153,105,255]
private def bit (i : Fin 16) (j : Fin 8) := (mask i).testBit j.val
private def below (i j : Fin 16) : Prop := ∀ a : Fin 8, bit i a=true → bit j a=true
private instance decidableFlatBelow (i j : Fin 16) : Decidable (below i j) :=
  inferInstanceAs (Decidable (∀ _ : Fin 8, _))
private def flat (i : Fin 16) : W 2 3 where
  carrier := {x | bit i (idx x)=true}
  zero_mem' := (show ∀ j : Fin 16, bit j (idx 0)=true by decide +kernel) i
  add_mem' := (show ∀ (j : Fin 16) (x y : V 2 3), bit j (idx x)=true → bit j (idx y)=true →
    bit j (idx (x+y))=true by decide +kernel) i _ _
  smul_mem' := (show ∀ (j : Fin 16) (a : ZMod 2) (x : V 2 3), bit j (idx x)=true →
    bit j (idx (a • x))=true by decide +kernel) i
private lemma flat_le (i j : Fin 16) : flat i ≤ flat j ↔ below i j := by
  constructor
  · intro H a A; have V := (by decide +kernel : ∀ a, idx (point a)=a) a
    have XX : point a∈flat i := by change bit i _=true; rwa [V]
    have YY : bit j (idx (point a))=true := H XX; rwa [V] at YY
  · exact fun h x X ↦ h (idx x) X
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
-- Check the closure condition on all 256 subsets of the eight vectors.
private lemma flats : Function.Bijective flat := by
  constructor
  · intro i j h; exact (by decide +kernel : ∀ i j : Fin 16, below i j → below j i → i=j) _ _
      ((flat_le ..).mp h.le) ((flat_le ..).mp h.ge)
  · intro U
    classical
    let s (a : Fin 8) : Bool := decide (point a∈U)
    have contains (x : V 2 3) : s (idx x)=true ↔ x∈U := by
      simp only [s,decide_eq_true_eq,(by decide +kernel : ∀ x : V 2 3, point (idx x)=x)]
    have table : ∀ f : Fin 8 → Bool, f (idx 0)=true →
        (∀ x y : V 2 3, f (idx x)=true → f (idx y)=true → f (idx (x+y))=true) →
        ∃ j : Fin 16, ∀ x : Fin 8, bit j x=f x := by decide +kernel
    obtain ⟨j,J⟩ := table s ((contains 0).mpr U.zero_mem) (fun x y X Y ↦
      (contains _).mpr (U.add_mem ((contains _).mp X) ((contains _).mp Y)))
    refine ⟨j,?_⟩; ext v; change bit j (idx v)=true ↔ _; rw [J,contains]
private def lineRow : Fin 21 → Fin 16 := ![1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,7,7]
private def planeRow : Fin 21 → Fin 16 :=
  ![8,9,10,8,11,12,8,13,14,9,11,13,9,12,14,10,11,14,10,12,13]
private def marked (r : Fin 21) (j : Fin 16) : Prop :=
  j=0 ∨ j=lineRow r ∨ j=planeRow r ∨ j=15
private instance decidableFlagEntry (r : Fin 21) (j : Fin 16) : Decidable (marked r j) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))
private def chainSet (r : Fin 21) : Set (W 2 3) := {u | ∃ j, marked r j ∧ flat j=u}
private lemma chainMem (r : Fin 21) (j : Fin 16) : flat j∈chainSet r ↔ marked r j := by
  constructor
  · rintro ⟨i,h,H⟩; rwa [← flats.1 H]
  · exact fun h ↦ ⟨j,h,rfl⟩
private def chain21 (r : Fin 21) : Flag (W 2 3) := by
  apply flagOf (chainSet r); intro u; obtain ⟨j,rfl⟩ := flats.2 u
  rw [chainMem]; have test := (by decide +kernel : ∀ r j, marked r j ↔
    ∀ i, marked r i → below j i ∨ below i j) r j
  constructor
  · rintro h _ ⟨i,I,rfl⟩; exact (test.mp h i I).imp (flat_le ..).mpr (flat_le ..).mpr
  · intro H; exact test.mpr (fun i I ↦ (H _ ((chainMem ..).mpr I)).imp
      (flat_le ..).mp (flat_le ..).mp)
private lemma chainBij : Function.Bijective chain21 := by
  constructor
  · intro r t H
    apply (show ∀ r t : Fin 21, (∀ j, marked r j ↔ marked t j) → r=t by decide +kernel) r t
    intro j; rw [← chainMem,← chainMem]; change flat j∈chain21 r ↔ flat j∈chain21 t; rw [H]
  · intro s
    have extend (a b : Fin 16) (ha : a.val < 8) (hb : 8 ≤ b.val)
        (comp : below a b ∨ below b a) :=
      (show ∀ a b : Fin 16, a.val < 8 → 8 ≤ b.val → below a b ∨ below b a →
        ∃ r : Fin 21, marked r a ∧ marked r b by decide +kernel) a b ha hb comp
    have cmp (i j : Fin 16) (I : flat i∈s) (J : flat j∈s) :=
      (s.le_or_le I J).imp (flat_le ..).mp (flat_le ..).mp
    have one (i j : Fin 16) (I : flat i∈s) (J : flat j∈s) :=
      (show ∀ i j : Fin 16, below i j ∨ below j i →
        ((0 < i.val ∧ i.val < 8 ∧ 0 < j.val ∧ j.val < 8) ∨
        (8 ≤ i.val ∧ i.val < 15 ∧ 8 ≤ j.val ∧ j.val < 15)) → i=j by decide +kernel)
        i j (cmp i j I J)
    have left : ∃ i : Fin 16, i.val < 8 ∧ flat i∈s ∧
        ∀ j : Fin 16, flat j∈s → 0 < j.val → j.val < 8 → j=i := by
      by_cases e : ∃ j : Fin 16, flat j∈s ∧ 0 < j.val ∧ j.val < 8
      · obtain ⟨i,I,L,U⟩ := e; exact ⟨i,U,I,fun j J l u ↦ one j i J I (Or.inl ⟨l,u,L,U⟩)⟩
      · have H : flat 0=⊥ := by apply le_antisymm _ bot_le; intro x X; exact
            (by decide +kernel : ∀ x : V 2 3, bit 0 (idx x)=true → x=0) x X
        exact ⟨0,by decide,H ▸ s.bot_mem,fun j J l u ↦ (e ⟨j,J,l,u⟩).elim⟩
    have right : ∃ i : Fin 16, 8 ≤ i.val ∧ flat i∈s ∧
        ∀ j : Fin 16, flat j∈s → 8 ≤ j.val → j.val < 15 → j=i := by
      by_cases e : ∃ j : Fin 16, flat j∈s ∧ 8 ≤ j.val ∧ j.val < 15
      · obtain ⟨i,I,L,U⟩ := e; exact ⟨i,L,I,fun j J l u ↦ one j i J I (Or.inr ⟨l,u,L,U⟩)⟩
      · have H : flat 15=⊤ := by apply top_unique; intro x _; exact
            (by decide +kernel : ∀ x : V 2 3, bit 15 (idx x)=true) x
        exact ⟨15,by decide,H ▸ s.top_mem,fun j J l u ↦ (e ⟨j,J,l,u⟩).elim⟩
    obtain ⟨i,L,I,U⟩ := left; obtain ⟨j,G,J,V⟩ := right
    obtain ⟨r,R,T⟩ := extend i j L G (cmp i j I J); refine ⟨r,Flag.ext ?_⟩
    apply Eq.symm; apply s.max_chain' (chain21 r).chain_le; intro v h
    obtain ⟨u,rfl⟩ := flats.2 v; apply (chainMem r u).mpr
    by_cases h0 : u=0; · exact Or.inl h0
    by_cases h15 : u=15; · exact Or.inr (Or.inr (Or.inr h15))
    by_cases h8 : u.val < 8
    · rwa [U u h (by omega) h8]
    · rwa [V u h (by omega) (by omega)]
end Fano

private lemma simpleFactors {Q : Type*} [CommRing Q] {p n : ℕ} [Fact p.Prime]
    (e : Q ≃+* D p n) :
    ∃ r : Q →+* ZMod p, (∀ x, r x=(e x).fst) ∧ Function.Surjective r ∧
      ∀ (M : Type*) [AddCommGroup M] [Module Q M], IsSimpleModule Q M →
        Nonempty (M ≃ₗ[Q] Q ⧸ RingHom.ker r) := by
  let r := (TrivSqZeroExt.fstHom (ZMod p) (ZMod p) (V p n)).toRingHom.comp e.toRingHom
  have sur : Function.Surjective r := fun x ↦ ⟨e.symm (TrivSqZeroExt.inl x),
    congrArg TrivSqZeroExt.fst (e.apply_symm_apply (TrivSqZeroExt.inl x))⟩
  refine ⟨r,fun _ ↦ rfl,sur,?_⟩; intro M _ _ H
  obtain ⟨I,m,h⟩ := isSimpleModule_iff_quot_maximal.mp H
  have eq : I=RingHom.ker r := by
    apply m.eq_of_le (RingHom.ker_isMaximal_of_surjective r sur).ne_top
    intro x hx; change r x=0; by_contra ne
    have u := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr ne : IsUnit (e x).fst)
    exact m.ne_top (I.eq_top_of_isUnit_mem hx (by simpa using u.map e.symm))
  rwa [← eq]

/-- **The ideals and composition flags of a prime-conductor fiber are controlled by subspaces.**
Let $K$ be a number field, $p$ a prime and $n$ a natural number, and let $(b_0,\dots,b_n)$ be a
$ℤ$-basis of $𝓞_K$ (rank $n+1$) with $b_0=1$. Put $O=ℤ+p𝓞_K$, $Q=O/pO$ and $V=𝔽_p^n$. Then:
* there is a ring isomorphism $e$ from $Q$ onto the square-zero extension $𝔽_p\oplus V$ sending
  the class of $m+pw$ (with $m\in ℤ$, $w\in 𝓞_K$) to $m \bmod p$ together with the coordinates
  $w_1,\dots,w_n$ of $w$ on $b_1,\dots,b_n$, reduced mod $p$;
* there is an order isomorphism onto the ideals of $Q$ from the subspaces of $V$ with a top
  element adjoined, taking a subspace $U$ to the ideal of all $x$ with $e(x)\in 0\oplus U$; so in
  these square-zero coordinates the proper ideals of $Q$ are exactly the ideals $0\oplus U$, and
  the whole ring is adjoined to complete the flags;
* the first projection composed with $e$ is a surjective ring map $r:Q\to 𝔽_p$, and every simple
  $Q$-module is isomorphic to $Q/\ker r$;
* the complete flags (maximal chains) of subspaces of $V$ are in bijection with the complete
  flags of ideals of $Q$;
* the ideals corresponding to the spans of the first $j$ standard basis vectors of $V$, for
  $0\le j\le n$, together with $Q$ itself, form a complete flag of ideals of $Q$;
* for $p=2$ and $n=3$, $Q$ has $17$ ideals and $21$ complete flags of ideals.

Source: K. Conrad, [*Ideal factorization*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/idealfactor.pdf),
Examples 8.2 and 8.11, pp. 21–22, 25. The formal flag uses the first $j$ nonconstant
coordinates; it agrees with the coordinate filtration of Example 8.11 after reversing the order
of the nonconstant basis vectors. The rank-one case $n=0$ is an extension: Example 8.2 assumes
degree greater than one. The square-zero presentation, the ideal classification and the counts
are derived here. -/
public theorem the_ideal_lattice_and_composition_flags_of_a_prime_conductor_fiber
    {K : Type*} [Field K] [NumberField K] (p n : ℕ) [Fact p.Prime]
    (B : Module.Basis (Fin (n + 1)) ℤ (𝓞 K)) (hB : B 0 = 1) :
    let O := orderOfConductor K p; let Q := O ⧸ span {(p:O)}
    let V := Fin n → ZMod p; let W := Submodule (ZMod p) V
    ∃ e : Q ≃+* TrivSqZeroExt (ZMod p) V, ∃ L : WithTop W ≃o Ideal Q,
      (∀ (m : ℤ) (w : 𝓞 K), e (Ideal.Quotient.mk _ (⟨m+p*(w:K),m,w,w.property,rfl⟩:O))=
        ⟨(m:ZMod p),fun i ↦ (B.equivFun w i.succ:ZMod p)⟩) ∧
      (∀ U : W, ∀ x : Q, x∈L ↑U ↔ (e x).fst=0 ∧ (e x).snd∈U) ∧
      (∃ r : Q →+* ZMod p, (∀ x, r x=(e x).fst) ∧ Function.Surjective r ∧
        ∀ (M : Type*) [AddCommGroup M] [Module Q M], IsSimpleModule Q M →
          Nonempty (M ≃ₗ[Q] Q ⧸ RingHom.ker r)) ∧
      Nonempty (Flag W ≃ Flag (Ideal Q)) ∧
      (∃ F : Flag (Ideal Q), ∀ I, I∈F ↔ I=⊤ ∨
        ∃ j : Fin (n+1), L ↑((Pi.basisFun (ZMod p) (Fin n)).flag j)=I) ∧
      (p=2 → n=3 → Nat.card (Ideal Q)=17 ∧ Nat.card (Flag (Ideal Q))=21) := by
  obtain ⟨e,E⟩ := fiber p B hB
  let Q := O (K := K) p ⧸ span {(p:O (K := K) p)}
  let L := (lattice (p:=p) (n:=n)).trans e.idealComapOrderIso
  let b := Pi.basisFun (ZMod p) (Fin n)
  let G := Flag.ofIsMaxChain _ b.isMaxChain_range_flag
  let H := (flagsTop (W p n)).trans (Flag.map L)
  refine ⟨e,L,E,fun _ _ ↦ Iff.rfl,simpleFactors e,⟨H⟩,⟨H G,?_⟩,?_⟩
  · intro I; change I∈(Flag.map L) (appendTop G) ↔ _; rw [← Flag.mem_coe_iff,Flag.coe_map]
    constructor
    · rintro ⟨x,X,rfl⟩; induction x using WithTop.recTopCoe
      · exact Or.inl L.map_top
      · obtain ⟨j,rfl⟩ := X; exact Or.inr ⟨j,rfl⟩
    · rintro (rfl|⟨j,rfl⟩)
      · exact ⟨⊤,trivial,L.map_top⟩
      · exact ⟨↑(b.flag j),show b.flag j∈Set.range b.flag from ⟨j,rfl⟩,rfl⟩
  · rintro rfl rfl
    have F : Fin 16 ≃ W 2 3 := Equiv.ofBijective flat flats
    have C : Fin 21 ≃ Flag (W 2 3) := Equiv.ofBijective chain21 chainBij
    constructor
    · rw [← Nat.card_congr L.toEquiv]; change Nat.card (Option (W 2 3))=17
      rw [← Nat.card_congr (Equiv.optionCongr F),
        Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_fin]
    · rw [← Nat.card_congr H,← Nat.card_congr C,Nat.card_fin]

end MetaMathlibExt
