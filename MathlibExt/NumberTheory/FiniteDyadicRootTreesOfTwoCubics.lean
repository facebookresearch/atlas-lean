/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic

/-! # Finite root trees of two cubics at two -/

namespace MetaMathlibExt
open PadicInt Polynomial
private abbrev Z := ℤ_[2]
private abbrev f {R : Type*} [CommRing R] (x : R) := x^3-x^2-2
private abbrev g {R : Type*} [CommRing R] (x : R) := x^3-x^2-2*x-8
private abbrev h {R : Type*} [CommRing R] (x : R) := 2*x^3-x^2-x-2
private noncomputable abbrev res (n : ℕ) := toZModPow (p:=2) n
private lemma red (n : ℕ) (x y : Z) : res n x=res n y ↔ (2:Z)^n∣x-y := by
  rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,ker_toZModPow,Ideal.mem_span_singleton]; rfl
private lemma low {n m : ℕ} (H : n ≤ m) {x y : Z} (E : res m x = res m y) : res n x=res n y := by
  rw [red] at E ⊢; exact (pow_dvd_pow _ H).trans E
private lemma unit {x : Z} : IsUnit x ↔ res 1 x≠0 := by
  rw [PadicInt.isUnit_iff]; have d := red 1 x 0
  simp only [map_zero,pow_one,sub_zero] at d
  change ‖x‖=1 ↔ ¬res 1 x=0; rw [d,← (show ‖x‖<1 ↔ (2:Z)∣x from norm_lt_one_iff_dvd x)]; constructor
  · intro h; rw [h]; exact lt_irrefl _
  · intro h; exact le_antisymm (norm_le_one _) (le_of_not_gt h)
private lemma root (p : ℤ[X]) (a : Z) (H : res 1 (aeval a p) = 0)
    (D : res 1 (aeval a p.derivative) ≠ 0) : ∃ r : Z, aeval r p=0 ∧ res 1 r=res 1 a := by
  have U := PadicInt.isUnit_iff.mp (unit.mpr D)
  have S : ‖aeval a p‖<1 := by
    apply (norm_lt_one_iff_dvd _).mpr
    have h := (red 1 (aeval a p) 0).mp (by simpa using H); simpa using h
  obtain ⟨r,R,K,_,_⟩ := hensels_lemma (F:=p) (a:=a) (by rwa [U,one_pow])
  exact ⟨r,R,(red 1 r a).mpr (by rw [pow_one]; apply (norm_lt_one_iff_dvd _).mp; rwa [U] at K)⟩
private lemma seeds : ∃ a d b c : Z, f a=0 ∧ g d=0 ∧ g b=0 ∧ g c=0 ∧
    res 1 a=1 ∧ res 1 d=1 ∧ res 2 b=0 ∧ res 2 c=2 := by
  let P : ℤ[X] := f X; let Q : ℤ[X] := g X; let H : ℤ[X] := h X
  have E (x : Z) : aeval x P=f x ∧ aeval x Q=g x ∧ aeval x H=h x := by simp [P,Q,H,f,g,h,map_ofNat]
  have W (x : Z) : aeval x P.derivative=3*x^2-2*x ∧ aeval x Q.derivative=3*x^2-2*x-2 ∧
      aeval x H.derivative=6*x^2-2*x-1 := by simp [P,Q,H,f,g,h,map_ofNat]; ring_nf
  obtain ⟨a,A,B⟩ := root P 1 (by rw [(E _).1]; norm_num [f,map_ofNat]; decide)
    (by rw [(W _).1]; norm_num [map_ofNat]; decide)
  obtain ⟨d,D,F⟩ := root Q 1 (by rw [(E _).2.1]; norm_num [g,map_ofNat]; decide)
    (by rw [(W _).2.1]; norm_num [map_ofNat]; decide)
  obtain ⟨b,I,J⟩ := root H 0 (by rw [(E _).2.2]; norm_num [h,map_ofNat]; decide)
    (by rw [(W _).2.2]; norm_num [map_ofNat]; decide)
  obtain ⟨c,K,L⟩ := root H 1 (by rw [(E _).2.2]; norm_num [h,map_ofNat]; decide)
    (by rw [(W _).2.2]; norm_num [map_ofNat]; decide)
  rw [(E _).2.2] at I K
  refine ⟨a,d,2*b,2*c,(E _).1 ▸ A,(E _).2.1 ▸ D,?_,?_,by simpa using B,by simpa using F,?_,?_⟩
  · dsimp [g,h] at *; linear_combination 4*I
  · dsimp [g,h] at *; linear_combination 4*K
  · obtain ⟨v,V⟩ := (red 1 b 0).mp J; rw [show b=2*v by linear_combination V]
    exact (red 2 _ 0).mpr ⟨v,by ring⟩ |>.trans (map_zero _)
  · obtain ⟨v,V⟩ := (red 1 c 1).mp L; rw [show c=1+2*v by linear_combination V]
    exact ((red 2 _ 2).mpr ⟨v,by ring⟩).trans (map_ofNat ..)
private lemma modf (x : Z) (n : ℕ) : res n (f x)=f (res n x) := by simp [f,map_ofNat]
private lemma modg (x : Z) (n : ℕ) : res n (g x)=g (res n x) := by simp [g,map_ofNat]
private noncomputable def slope (e : Bool) (x z : Z) := x^2+x*z+z^2-x-z-(if e then 2 else 0)
private lemma slopeF (x z : Z) (F : f z = 0) : f x=(x-z)*slope false x z := by
  dsimp [f,slope] at *; linear_combination F
private lemma slopeG (x z : Z) (F : g z = 0) : g x=(x-z)*slope true x z := by
  dsimp [g,slope] at *; linear_combination F
private lemma oddUnit (x z : Z) (e : Bool) (X : res 1 x = 1) (Y : res 1 z = 1) :
    IsUnit (slope e x z) := by
  apply unit.mpr; cases e <;>
    simp only [slope,Bool.false_eq_true,ite_false,ite_true,map_sub,map_add,map_mul,
      map_pow,map_ofNat,map_zero,X,Y] <;> decide
private lemma detect {x y z : Z} (n : ℕ) (U : IsUnit z) (E : y = x * z) :
    res n y=0 ↔ res n x=0 := by
  rw [E,map_mul]; simpa only [zero_mul] using (U.map (res n)).mul_left_inj (b:=res n x) (c:=0)
private lemma simple (a : Z) (A : f a = 0) (B : res 1 a = 1) (n : ℕ) (N : 2 ≤ n) (x : Z) :
    res n (f x)=0 ↔ res n x=res n a := by
  constructor
  · intro X; have Y := low N (y:=0) (by simpa using X : res n (f x)=res n 0)
    rw [modf,map_zero] at Y
    have J := (by decide : ∀ z : ZMod (2^2), f z=0 → (z.cast:ZMod (2^1))=1) _ Y
    rw [cast_toZModPow 1 2 (by decide)] at J
    have D := (detect n (oddUnit x a false J B) (slopeF x a A)).mp X
    rwa [map_sub,sub_eq_zero] at D
  · intro H; rw [modf,H,← modf,A,map_zero]
private lemma tieSlope (x z : Z) (E : res 2 x = res 2 z) (Y : res 2 z = 0 ∨ res 2 z = 2) :
    ∃ u : Z, IsUnit u ∧ slope true x z=2*u := by
  have T : res 2 (slope true x z)=2 := by
    dsimp [slope]; simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,E]
    rcases Y with H|H <;> rw [H] <;> decide
  obtain ⟨k,K⟩ := (red 2 _ 2).mp (T.trans (map_ofNat ..).symm)
  refine ⟨1+2*k,unit.mpr ?_,by linear_combination K⟩
  simp only [map_add,map_mul,map_one,map_ofNat]
  rw [show (2:ZMod (2^1))=0 by decide,zero_mul,add_zero]; decide
private lemma near {x z : Z} (n : ℕ) (E : res 2 x = res 2 z) (Y : res 2 z = 0 ∨ res 2 z = 2)
    (F : g z = 0) :
    res (n+1) (g x)=0 ↔ res n x=res n z := by
  obtain ⟨u,U,T⟩ := tieSlope x z E Y; have L := slopeG x z F; rw [T] at L
  have K : g x=(2*(x-z))*u := by linear_combination L
  rw [detect (n+1) U K,← map_zero (res (n+1)),red,red,sub_zero,pow_succ' (2:Z)]
  exact mul_dvd_mul_iff_left (by norm_num)
private lemma classify (d b c : Z) (D : g d = 0) (B : g b = 0) (C : g c = 0) (L : res 1 d = 1)
    (U : res 2 b = 0) (V : res 2 c = 2) (n : ℕ) (N : 2 ≤ n) (x : Z) : res (n+1) (g x)=0 ↔
      res (n+1) x=res (n+1) d ∨ res n x=res n b ∨ res n x=res n c := by
  have choices : res 1 x=1 ∨ res 2 x=0 ∨ res 2 x=2 := by
    have h := (by decide : ∀ q : ZMod (2^2), (q.cast:ZMod (2^1))=1 ∨ q=0 ∨ q=2) (res 2 x)
    rwa [cast_toZModPow 1 2 (by decide)] at h
  constructor
  · intro X; rcases choices with h|h|h
    · left; have T := (detect _ (oddUnit _ _ true h L) (slopeG _ _ D)).mp X
      rwa [map_sub,sub_eq_zero] at T
    · exact Or.inr (Or.inl ((near n (h.trans U.symm) (Or.inl U) B).mp X))
    · exact Or.inr (Or.inr ((near n (h.trans V.symm) (Or.inr V) C).mp X))
  · rintro (h|h|h)
    · rw [modg,h,← modg,D,map_zero]
    · exact (near n (low N h) (Or.inl U) B).mpr h
    · exact (near n (low N h) (Or.inr V) C).mpr h

private abbrev cut (n : ℕ) :=
  ZMod.castHom (show 2^n∣2^(n+1) from pow_dvd_pow _ (by omega)) (ZMod (2^n))
private lemma cut_res (n : ℕ) (x : Z) : cut n (res (n+1) x)=res n x :=
  cast_toZModPow _ _ (by omega) _
private lemma fiber (n : ℕ) (y : ZMod (2 ^ n)) : {x | cut n x=y}.ncard=2 := by
  let N := 2^n; have pos : 0<N := by positivity
  let b : ZMod (2^(n+1)) := y.val; let c : ZMod (2^(n+1)) := (y.val+N:ℕ)
  have Y : y.val<N := y.val_lt
  have B : b.val=y.val := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt]; change _<N*2; omega
  have C : c.val=y.val+N := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt]; change _<N*2; omega
  have mem (x : ZMod (2^(n+1))) : cut n x=y ↔ x.val%N=y.val := by
    rw [← (ZMod.val_injective _).eq_iff]
    conv_lhs => lhs; rw [← ZMod.natCast_zmod_val x,map_natCast,ZMod.val_natCast]
  have eq : {x | cut n x=y}={b,c} := by
    ext x; change cut n x=y ↔ x=b ∨ x=c
    rw [mem,← (ZMod.val_injective _).eq_iff,← (ZMod.val_injective _).eq_iff,B,C]
    have X : x.val<N*2 := x.val_lt; by_cases h : x.val<N
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [Nat.mod_eq_sub_mod (by omega : N≤x.val),Nat.mod_eq_of_lt (by omega : x.val-N<N)]; omega
  rw [eq,Set.ncard_pair]; intro h; have E := congrArg ZMod.val h; rw [B,C] at E; omega
private lemma count (n : ℕ) (d : ZMod (2 ^ (n + 1))) (b c : ZMod (2 ^ n))
    (A : cut n d ≠ b) (B : cut n d ≠ c) (C : b ≠ c) :
    {x : ZMod (2^(n+1)) | x=d ∨ cut n x=b ∨ cut n x=c}.ncard=5 := by
  let S := {x | cut n x=b}; let T := {x | cut n x=c}
  have L : Disjoint S T := Set.disjoint_left.mpr (fun _ h k ↦ C (h.symm.trans k))
  have H : Disjoint {d} (S∪T) := Set.disjoint_left.mpr (by
    rintro _ rfl (t|t)
    · exact A t
    · exact B t)
  change ({d}∪(S∪T)).ncard=5
  rw [Set.ncard_union_eq H,Set.ncard_union_eq L,Set.ncard_singleton,fiber,fiber]
private lemma limitRoots {d b c x : Z}
    (H : ∀ n ≥ 2, res (n + 1) x = res (n + 1) d ∨ res n x = res n b ∨ res n x = res n c) :
    x=d ∨ x=b ∨ x=c := by
  by_contra! neq; have find (z : Z) (Z0 : x≠z) : ∃ n, res n x≠res n z := by
    by_contra! h; exact Z0 (ext_of_toZModPow.mp h)
  obtain ⟨i,I⟩ := find _ neq.1; obtain ⟨j,J⟩ := find _ neq.2.1; obtain ⟨k,K⟩ := find _ neq.2.2
  rcases H (i+j+k+2) (by omega) with h|h|h
  · exact I (low (by omega) h)
  · exact J (low (by omega) h)
  · exact K (low (by omega) h)

/-- **Two cubics with the same dyadic reduction have different finite root trees.**
Let $F=X^3-X^2-2$ and $G=X^3-X^2-2X-8$; both reduce to $X^2(X-1)$ modulo $2$. For $F$ the even class
disappears modulo $4$. For $G$, two even $2$-adic roots each contribute two classes at every
precision from $8$ onward, while the odd root contributes only its own reduction.

Source: K. Conrad, [*Hensel's lemma*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf),
Examples 2.6, 2.7 and 4.4 and Remark 2.3, pp. 3, 7. Example 2.6 with Remark 2.3 gives the clauses
on $F$, and Remark 2.3 the odd class of $G$ modulo $2^{k+1}$. The even classes of $G$ modulo
$2^{k+1}$ for $k \ge 2$, the counts for $G$ and its roots modulo $256$ are derived here. -/
public theorem the_finite_dyadic_root_trees_of_two_cubics_with_the_same_reduction :
    let F {R : Type} [CommRing R] (x : R) := x^3-x^2-2
    let G {R : Type} [CommRing R] (x : R) := x^3-x^2-2*x-8
    ∃ a d b c : ℤ_[2], (∀ x : ℤ_[2], F x=0 ↔ x=a) ∧ (∀ x : ℤ_[2], G x=0 ↔ x=d ∨ x=b ∨ x=c) ∧
      toZModPow 1 a=1 ∧ toZModPow 1 d=1 ∧ toZModPow 2 b=0 ∧ toZModPow 2 c=2 ∧
      (∀ k ≥ 2, ∀ x : ZMod (2^k), F x=0 ↔ x=toZModPow k a) ∧
      (∀ k ≥ 2, ∀ x : ZMod (2^(k+1)), G x=0 ↔ x=toZModPow (k+1) d ∨
        (x.cast:ZMod (2^k))=toZModPow k b ∨ (x.cast:ZMod (2^k))=toZModPow k c) ∧
      (∀ k ≥ 1, {x : ZMod (2^k) | G x=0}.ncard=if k=1 then 2 else if k=2 then 3 else 5) ∧
      {x : ZMod 256 | F x=0}={51} ∧ {x : ZMod 256 | G x=0}={84,86,87,212,214} := by
  classical
  obtain ⟨a,d,b,c,A,D,B,C,X,Y,U,V⟩ := seeds
  have F (k : ℕ) (h : 2≤k) (x : ZMod (2^k)) : f x=0 ↔ x=res k a := by
    obtain ⟨z,rfl⟩ := ZMod.ringHom_surjective (res k) x; rw [← modf]; exact simple a A X k h z
  have G (k : ℕ) (h : 2≤k) (x : ZMod (2^(k+1))) : g x=0 ↔ x=res (k+1) d ∨
      cut k x=res k b ∨ cut k x=res k c := by
    obtain ⟨z,rfl⟩ := ZMod.ringHom_surjective (res (k+1)) x; rw [← modg,cut_res]
    exact classify d b c D B C Y U V k h z
  refine ⟨a,d,b,c,?_,?_,X,Y,U,V,F,G,?_,?_,?_⟩
  · intro z; constructor
    · intro h; change f z=0 at h; apply ext_of_toZModPow.mp; intro k
      exact low (by omega : k≤k+2) ((simple a A X _ (by omega) z).mp (by rw [h,map_zero]))
    · rintro rfl; exact A
  · intro z; constructor
    · intro h; change g z=0 at h; apply limitRoots; intro k K
      exact (classify d b c D B C Y U V k K z).mp (by rw [h,map_zero])
    · rintro (rfl|rfl|rfl) <;> assumption
  · intro k K; rcases k with _|_|_|n
    · omega
    · change {x : ZMod 2 | g x=0}.ncard=2
      rw [show {x : ZMod 2 | g x=0}=Set.univ by ext x; revert x; decide,
        Set.ncard_univ,Nat.card_zmod]
    · change {x : ZMod 4 | g x=0}.ncard=3
      rw [show {x : ZMod 4 | g x=0}={0,2,3} by ext x; revert x; decide]
      rw [Set.ncard_insert_of_notMem (by decide : (0:ZMod 4)∉({2,3}:Set (ZMod 4))),
        Set.ncard_pair (by decide : (2:ZMod 4)≠3)]
    · let j := n+2; change {x : ZMod (2^(j+1)) | g x=0}.ncard=5
      have h : 2≤j := by omega
      simp only [G j h]
      have diff (z : Z) (Z0 : res 2 z = 0 ∨ res 2 z = 2) : res j d≠res j z := by
        intro H; have lowZ := low (by omega : 1≤j) H
        rw [Y,← cast_toZModPow 1 2 (by decide) z] at lowZ
        rcases Z0 with q|q <;> rw [q] at lowZ <;> contradiction
      apply count
      · rw [cut_res]; exact diff _ (Or.inl U)
      · rw [cut_res]; exact diff _ (Or.inr V)
      · intro h; exact (by decide : (0:ZMod 4)≠2) (U.symm.trans ((low (by omega) h).trans V))
  · ext x; revert x; decide +kernel
  · ext x; revert x; decide +kernel

end MetaMathlibExt
