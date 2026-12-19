/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic.LinearCombination

/-!
# Fixed vectors of the integral Frobenius matrix

The second column of the matrix minus the identity already generates the ideal of all its
entries. Bézout row operations reduce the fixed-vector equations to two scalar annihilators.
This works over a composite modulus too: knowing just the determinant or the number of
solutions would not determine the group structure.

## References

* A. V. Sutherland, MIT 18.786, Spring 2024, Lecture 22, Theorem 22.1 and the norm equation
  following Corollary 22.2, p. 1, <https://math.mit.edu/classes/18.786/2024/LectureNotes22.pdf>.
-/

namespace MathlibExt.NumberTheory

open Matrix

/-- **Fixed vectors of a modular matrix.**
For a two-by-two matrix $M$ over the integers modulo $m$, this is the additive subgroup of
column vectors $v$ satisfying $Mv=v$. -/
@[expose] public def fixedVectorsMod {m : ℕ} (M : Matrix (Fin 2) (Fin 2) (ZMod m)) :
    AddSubgroup (Fin 2 → ZMod m) where
  carrier := {v | M *ᵥ v = v}
  zero_mem' := mulVec_zero _
  add_mem' hx hy := (mulVec_add ..).trans (congrArg₂ (·+·) hx hy)
  neg_mem' hx := (mulVec_neg ..).trans (congrArg Neg.neg hx)

private abbrev ann (m n : ℕ) := (nsmulAddMonoidHom n : ZMod m →+ ZMod m).ker
private lemma mem_ann {m n : ℕ} {x : ZMod m} : x ∈ ann m n ↔ (n:ZMod m)*x=0 := by
  rw [ann,AddMonoidHom.mem_ker,nsmulAddMonoidHom_apply,nsmul_eq_mul]
private noncomputable def annEquiv (m n : ℕ) [NeZero m] : ann m n ≃+ ZMod (m.gcd n) :=
  (zmodAddCyclicAddEquiv (G := ann m n) inferInstance).symm.trans
    (ZMod.ringEquivCongr (by simpa only [Nat.card_zmod] using
      IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod m) n)).toAddEquiv

private lemma reduce {R : Type*} [CommRing R] (D S B t k U V x y : R) (bez : U * B + V * S = 1) :
    let L := U*(S+B*t)+V*(B*k); let E := D*((S+B*t)*S-B^2*k)
    (D*((S+B*t)*x+B*y)=0 ∧ D*(B*k*x+S*y)=0) ↔ (D*(y+L*x)=0 ∧ E*x=0) := by
  intro L E; dsimp only [L,E]; constructor
  · rintro ⟨a,b⟩; exact ⟨by linear_combination U*a+V*b-D*y*bez,by linear_combination S*a-B*b⟩
  · rintro ⟨a,b⟩; constructor
    · linear_combination B*a+V*b-D*(S+B*t)*x*bez
    · linear_combination S*a-U*b-D*B*k*x*bez

private noncomputable def shear {m d e : ℕ} {M : Matrix (Fin 2) (Fin 2) (ZMod m)}
    (L : ZMod m) (H : ∀ v : Fin 2 → ZMod m, v ∈ fixedVectorsMod M ↔
      (d:ZMod m)*(v 1+L*v 0)=0 ∧ (e:ZMod m)*v 0=0) :
    fixedVectorsMod M ≃+ ann m d × ann m e where
  toFun v := (⟨v.val 1+L*v.val 0,mem_ann.mpr ((H _).mp v.property).1⟩,
    ⟨v.val 0,mem_ann.mpr ((H _).mp v.property).2⟩)
  invFun w := ⟨![w.2.val,w.1.val-L*w.2.val],(H _).mpr ⟨by simpa using mem_ann.mp w.1.property,
    by simpa using mem_ann.mp w.2.property⟩⟩
  left_inv v := by apply Subtype.ext; funext i; fin_cases i <;> simp
  right_inv w := by apply Prod.ext <;> apply Subtype.ext <;> simp
  map_add' v w := by apply Prod.ext <;> apply Subtype.ext <;> simp [mul_add]; ring

/-- **The two invariant factors of the Duke–Tóth fixed subgroup modulo any level.**
Use integral coordinates $s,b,k,\delta$ for the Frobenius matrix
$A=\begin{pmatrix}s+1+b\delta & b\\ bk & s+1\end{pmatrix}$:
$\delta$ is zero or one, the discriminant parameter is $4k+\delta$, the trace is
$a=2(s+1)+b\delta$ and the determinant is $q$. Thus $s=(a-b\delta)/2-1$.
Unconditionally the determinant satisfies the norm equation $4q=a^2-b^2(4k+\delta)$.
Let $h=q+1-a$ and $d=\gcd(b,s)$. If $h>0$, then $d$ divides $h/d$, and for every $m>0$ the
fixed vectors of $A$ modulo $m$ form a group isomorphic to the product of cyclic groups of
orders $\gcd(m,d)$ and $\gcd(m,h/d)$.

Source: A. V. Sutherland, MIT 18.786, Spring 2024, Lecture 22, Theorem 22.1 and the norm
equation following Corollary 22.2, p. 1,
<https://math.mit.edu/classes/18.786/2024/LectureNotes22.pdf>. This integral-matrix and
fixed-group calculation is derived here; the geometric Frobenius realization is not reproved. -/
public theorem duke_toth_fixed_factors (m : ℕ) [NeZero m] (s b k δ : ℤ) (hδ : δ = 0 ∨ δ = 1) :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![s+1+b*δ,b;b*k,s+1]
    let a := 2*(s+1)+b*δ; let q := A.det; let h := q+1-a; let d := b.gcd s
    4*q = a^2-b^2*(4*k+δ) ∧ (0<h → d ∣ h.natAbs / d ∧
      Nonempty (fixedVectorsMod (A.map (Int.castRingHom (ZMod m))) ≃+
        ZMod (m.gcd d) × ZMod (m.gcd (h.natAbs / d)))) := by
  intro A a q h d
  have hq : q = (s+1+b*δ)*(s+1)-b*(b*k) := by simp [q,A,det_fin_two]
  constructor
  · rcases hδ with rfl|rfl <;> rw [hq] <;> dsimp [a] <;> ring
  intro hh
  have hD : 0 < d := by
    by_contra! H; have hd : b.gcd s = 0 := Nat.eq_zero_of_le_zero H
    obtain ⟨rfl,rfl⟩ := Int.gcd_eq_zero_iff.mp hd; simp [h,a,hq] at hh
  obtain ⟨B,S,hc,hb,hs⟩ := Int.exists_gcd_one hD
  change b = B*(d:ℤ) at hb; change s = S*(d:ℤ) at hs
  let U := Int.gcdA B S; let V := Int.gcdB B S
  have bez : U*B+V*S=1 := by rw [mul_comm U,mul_comm V,← Int.gcd_eq_gcd_ab,hc]; rfl
  let e := (d:ℤ)*((S+B*δ)*S-B^2*k); let l := U*(S+B*δ)+V*(B*k)
  have hdE : h = (d:ℤ)*e := by
    dsimp [h,a,e]; rw [hq,hb,hs]; ring
  have hepos : 0<e := pos_of_mul_pos_right (hdE ▸ hh) (by positivity : 0 ≤ (d:ℤ))
  have divE : h.natAbs / d = e.natAbs := by
    rw [hdE,Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_div_cancel_left _ hD]
  rw [divE]; refine ⟨?_,?_⟩
  · exact (show d ∣ (d:ℤ).natAbs * ((S+B*δ)*S-B^2*k).natAbs from dvd_mul_right ..)
      |>.trans (by rw [← Int.natAbs_mul])
  let R := ZMod m
  have H (v : Fin 2 → R) : v ∈ fixedVectorsMod (A.map (Int.castRingHom R)) ↔
      (d:R)*(v 1+(l:R)*v 0)=0 ∧ (e.natAbs:R)*v 0=0 := by
    have eq : v ∈ fixedVectorsMod (A.map (Int.castRingHom R)) ↔
        ((s:R)+b*δ)*v 0+b*v 1=0 ∧ (b:R)*k*v 0+s*v 1=0 := by
      change _ *ᵥ _ = _ ↔ _; rw [funext_iff,Fin.forall_fin_two]
      suffices H : ((((s:R)+1+b*δ)*v 0+b*v 1 = v 0) ∧
          ((b:R)*k*v 0+(s+1)*v 1 = v 1)) ↔ _ by
        simpa [A,mulVec,dotProduct,Fin.sum_univ_succ] using H
      constructor <;> rintro ⟨h,j⟩ <;> constructor <;>
        first | linear_combination h | linear_combination j
    rw [eq,show (e.natAbs:R)=(e:R) by
      simpa using congrArg (Int.castRingHom R) (Int.natAbs_of_nonneg hepos.le)]
    have bb : (b:R)=(B:R)*d := by simpa using congrArg (Int.castRingHom R) hb
    have ss : (s:R)=(S:R)*d := by simpa using congrArg (Int.castRingHom R) hs
    have be : (U:R)*B+V*S=1 := by simpa using congrArg (Int.castRingHom R) bez
    rw [bb,ss]; dsimp [l,e]; push_cast
    convert reduce (d:R) (S:R) (B:R) (δ:R) (k:R) (U:R) (V:R) (v 0) (v 1) be using 2 <;> ring_nf
  exact ⟨(shear (l:R) H).trans ((annEquiv m d).prodCongr (annEquiv m e.natAbs))⟩

/-- **Two distinct level-four fixed groups with trace two and determinant five.**
The matrices for $(a,q)=(2,5)$ and $(b,\Delta)=(2,-4),(1,-16)$ both have four fixed
vectors modulo four. The first fixed group is the product of two groups of order two;
the second is cyclic of order four.

Source: A. V. Sutherland, MIT 18.786, Spring 2024, Lecture 22, Theorem 22.1, p. 1,
<https://math.mit.edu/classes/18.786/2024/LectureNotes22.pdf>. This example is derived here. -/
public theorem duke_toth_trace_two_level_four :
    Nonempty (fixedVectorsMod (!![1,2;-2,1] : Matrix (Fin 2) (Fin 2) (ZMod 4)) ≃+
      ZMod 2 × ZMod 2) ∧
    Nonempty (fixedVectorsMod (!![1,1;-4,1] : Matrix (Fin 2) (Fin 2) (ZMod 4)) ≃+ ZMod 4) := by
  have a := ((duke_toth_fixed_factors 4 0 2 (-1) 0 (Or.inl rfl)).2 (by decide +kernel)).2
  have b := ((duke_toth_fixed_factors 4 0 1 (-4) 0 (Or.inl rfl)).2 (by decide +kernel)).2
  constructor
  · have hA : (!![0+1+2*0,2;2*(-1),0+1] : Matrix (Fin 2) (Fin 2) ℤ).map
        (Int.castRingHom (ZMod 4)) = !![1,2;-2,1] := by decide +kernel
    rw [hA] at a; exact a
  · let f : ZMod 1 × ZMod 4 →+ ZMod 4 := AddMonoidHom.snd _ _
    have hf : Function.Bijective f := ⟨fun x y h ↦ Prod.ext (Subsingleton.elim ..) h,
      fun y ↦ ⟨(0,y),rfl⟩⟩
    have hB : (!![0+1+1*0,1;1*(-4),0+1] : Matrix (Fin 2) (Fin 2) ℤ).map
        (Int.castRingHom (ZMod 4)) = !![1,1;-4,1] := by decide +kernel
    rw [hB] at b; obtain ⟨e⟩ := b
    exact ⟨e.trans (AddEquiv.ofBijective f hf)⟩

end MathlibExt.NumberTheory
