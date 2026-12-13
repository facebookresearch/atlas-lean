/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic

/-! # Anonymous finite retry-depth laws on an unknown integer clock -/

@[expose] public section
namespace RetryDilations
open Finset Polynomial

/-- **The aggregate failure reading averages powers of an unknown per-setting failure base.**
Fix a finite set of possible integer retry depths, with a probability mass
at each occupied depth. At setting j each attempt independently fails with
probability q to the j. A run of depth d fails if all its attempts fail.
The detector adds a constant floor to a common gain times the resulting
failure probability. The algebraic definition also permits arbitrary real
parameters, unnormalized weights, and depth zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies independent trials.
The clock-sampled detector is local. Defined here. -/
def reading (D : Finset ℕ) (p : ℕ → ℝ) (q gain floor : ℝ) (j : ℕ) : ℝ :=
  floor+gain*∑ d ∈ D,p d*(q^d)^j

private def atoms (A : Finset ℝ) (w : ℝ → ℝ) (j : ℕ) := ∑ x ∈ A,w x*x^j

private theorem evalSum (A : Finset ℝ) (w : ℝ → ℝ) (N : ℕ) (P : ℝ[X]) (deg : P.natDegree ≤ N) :
    (∑ x ∈ A,w x*P.eval x)=∑ j ∈ range (N+1),P.coeff j*atoms A w j := by
  simp_rw [Polynomial.eval_eq_sum_range' (show P.natDegree<N+1 by omega),mul_sum]
  rw [sum_comm]; apply sum_congr rfl; intro j _; rw [atoms,mul_sum]; apply sum_congr rfl
  intro x _; ring

private noncomputable def vanish (S : Finset ℝ) : ℝ[X] := ∏ x ∈ S,(X-C x)

private theorem degree (S : Finset ℝ) : (vanish S).natDegree≤S.card := by
  simp [vanish]

private theorem zeros (S : Finset ℝ) (x : ℝ) : (vanish S).eval x=0 ↔ x ∈ S := by
  classical
  simp only [vanish,eval_prod,eval_sub,eval_X,eval_C,prod_eq_zero_iff,sub_eq_zero]; aesop

/-- **Twice the observed support size suffices even against competitors with no size bound.**
Two finite atomic measures have strictly positive masses at every one of
their listed real sites. Let r be the number of sites of the first measure.
Agreement of the power moments from degree zero through twice r forces their
supports and every mass there to agree. No upper bound is imposed on the
second support. This intermediate statement does not presume that the
physical clock or retry depths are known.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite random
choices. The positive-support comparison is local. Proved here. -/
theorem support (A B : Finset ℝ) (w v : ℝ → ℝ) (wp : ∀ x ∈ A, 0 < w x)
    (vp : ∀ x ∈ B, 0 < v x)
    (obs : ∀ j ≤ 2 * A.card, (∑ x ∈ A, w x * x ^ j) = ∑ y ∈ B, v y * y ^ j) :
    A=B ∧ ∀ x ∈ A,w x=v x := by
  classical
  have test (P : ℝ[X]) (deg : P.natDegree≤2*A.card) :
      (∑ x ∈ A,w x*P.eval x)=∑ x ∈ B,v x*P.eval x := by
    rw [evalSum A w _ P deg,evalSum B v _ P deg]; apply sum_congr rfl
    intro j jm; rw [show atoms A w j=atoms B v j from obs j (by have := mem_range.mp jm; omega)]
  have hi : ((vanish A)^2).natDegree≤2*A.card :=
    (natDegree_pow_le).trans (by gcongr; exact degree A)
  have zero:=test _ hi; simp only [eval_pow] at zero
  have az : (∑ x ∈ A,w x*((vanish A).eval x)^2)=0 :=
    sum_eq_zero (fun i im => by rw [(zeros ..).mpr im]; simp)
  rw [az] at zero; have each:=(sum_eq_zero_iff_of_nonneg
    (fun x (m : x ∈ B) => mul_nonneg (vp x m).le (sq_nonneg ((vanish A).eval x)))).mp zero.symm
  have incl : B⊆A := by
    intro x m; apply (zeros A x).mp
    have z:=(mul_eq_zero.mp (each x m)).resolve_left (vp x m).ne'
    by_contra ne; exact (pow_ne_zero 2 ne) z
  have isolate (S : Finset ℝ) (x : ℝ) (sx : S⊆A) (p : ℝ → ℝ) :
      (∑ y ∈ S,p y*(vanish (A.erase x)).eval y)=
        if x ∈ S then p x*(vanish (A.erase x)).eval x else 0 := by
    by_cases xm : x ∈ S
    · rw [ite_eq_left xm]; apply sum_eq_single_of_mem x xm
      intro y ym ne; rw [(zeros ..).mpr (mem_erase.mpr ⟨ne,sx ym⟩),mul_zero]
    · rw [ite_eq_right xm]; apply sum_eq_zero; intro y ym
      rw [(zeros ..).mpr (mem_erase.mpr ⟨by rintro rfl; contradiction,sx ym⟩),mul_zero]
  have recover x (xm : x ∈ A) : x ∈ B ∧ w x=v x := by
    have deg:=degree (A.erase x); have sz:=card_le_card (erase_subset x A)
    have h:=test (vanish (A.erase x)) (by omega)
    rw [isolate A x (subset_refl A),isolate B x incl,ite_eq_left xm] at h
    have nz : (vanish (A.erase x)).eval x≠0 := fun h => notMem_erase x A ((zeros ..).mp h)
    by_cases xx : x ∈ B
    · rw [ite_eq_left xx] at h; exact ⟨xx,mul_right_cancel₀ nz h⟩
    · rw [ite_eq_right xx] at h; exact False.elim ((mul_ne_zero (wp x xm).ne' nz) h)
  exact ⟨Subset.antisymm (fun x xm => (recover x xm).1) incl,fun x xm => (recover x xm).2⟩

private theorem diffs (D : Finset ℕ) (p : ℕ → ℝ) (q g f : ℝ) (j : ℕ) :
    reading D p q g f j-reading D p q g f (j+1)=∑ d ∈ D,(g*p d*(1-q^d))*(q^d)^j := by
  dsimp [reading]; rw [add_sub_add_left_eq_sub,←mul_sub,←sum_sub_distrib,mul_sum]
  apply sum_congr rfl; intro x _; rw [pow_succ]; ring

/-- **Clocks giving the same effective rate at each occupied depth differ by one integer dilation.**
Use a finite nonempty indexing of distinct or repeated occupied depths. Both
bases are positive, the first is strictly below one, and all the listed
depths are positive integers. Suppose their effective failure rates coincide
index by index. Divide each depth profile by the greatest common divisor of
its entries. The resulting primitive depth lists coincide, and the two bases
to the powers of their respective greatest common divisors coincide. Thus
clock aliases are simultaneous dilations, not independent relabelings of
individual depths. No neighboring occupied depths or known total depth budget
is required.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies repeated trials. The
primitive-depth conclusion is local. Proved here. -/
theorem lattice {I : Type*} [Fintype I] [Nonempty I] (a b : I → ℕ) (q t : ℝ)
    (qp : 0 < q) (ql : q < 1) (tp : 0 < t) (ap : ∀ i, 0 < a i) (bp : ∀ i, 0 < b i)
    (eq : ∀ i, q ^ a i = t ^ b i) :
    let g:=univ.gcd a
    let h:=univ.gcd b
    q^g=t^h ∧ ∀ i,a i/g=b i/h := by
  classical
  intro g h; let k:=Classical.choice ‹Nonempty I›
  have ag i : g ∣ a i := gcd_dvd (mem_univ i)
  have bh i : h ∣ b i := gcd_dvd (mem_univ i)
  have gp : 0<g := Nat.pos_of_dvd_of_pos (ag k) (ap k)
  have hp : 0<h := Nat.pos_of_dvd_of_pos (bh k) (bp k)
  have prop i j : a i*b j=a j*b i := by
    apply pow_right_injective₀ qp ql.ne
    change q^(a i*b j)=q^(a j*b i)
    rw [pow_mul,pow_mul,eq i,eq j,←pow_mul,←pow_mul,Nat.mul_comm]
  have cross i : a i*h=g*b i := by
    have e : (fun j => a i*b j)=(fun j => a j*b i) := funext (prop i)
    have x:=congrArg (fun f : I → ℕ => univ.gcd f) e
    simpa only [g,h,Finset.gcd_mul_left,Finset.gcd_mul_right,normalize_eq] using x
  have pr i : a i/g=b i/h := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<g*h by positivity)
    calc a i/g*(g*h)=a i*h := by rw [←Nat.mul_assoc,Nat.div_mul_cancel (ag i)]
         _ = g*b i := cross i
         _ = b i/h*(g*h) := by rw [mul_comm g h,←Nat.mul_assoc,Nat.div_mul_cancel (bh i),mul_comm]
  refine ⟨?_,pr⟩; let n:=a k/g
  have nonzero : n≠0 := by
    intro z; have y:=Nat.div_mul_cancel (ag k); change n*g=_ at y; rw [z,zero_mul] at y
    exact (ap k).ne y
  have powEq : (q^g)^n=(t^h)^n := by
    rw [←pow_mul,←pow_mul,mul_comm g n,Nat.div_mul_cancel (ag k),show n=b k/h from pr k,
      mul_comm h,Nat.div_mul_cancel (bh k),eq]
  exact (pow_left_inj₀ (by positivity) (by positivity) nonzero).mp powEq

private noncomputable def decoded (q : ℝ) (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  open scoped Classical in
  if h : ∃ n : ℕ, q^n=x then f h.choose else 0

private theorem decodeAt (q : ℝ) (qp : 0 < q) (ql : q < 1) (f : ℕ → ℝ) (n : ℕ) :
    decoded q f (q^n)=f n := by
  classical
  have witness : ∃ m : ℕ,q^m=q^n := ⟨n,rfl⟩
  simp only [decoded,dite_eq_left witness]; congr 1
  exact pow_right_injective₀ qp ql.ne witness.choose_spec

private theorem imageSum (D : Finset ℕ) (q : ℝ) (qp : 0 < q) (ql : q < 1) (f : ℕ → ℝ) (j : ℕ) :
    (∑ x ∈ D.image (fun k => q^k),decoded q f x*x^j)=∑ k ∈ D,f k*(q^k)^j := by
  classical
  rw [sum_image (pow_right_injective₀ qp ql.ne).injOn]; simp_rw [decodeAt q qp ql]

/-- **Two more readings than twice the number of occupied depths recover every effective mass.**
One reference routine has positive normalized mass at each of r different
positive integer depths. Its rival may use any finite number of distinct
positive depths, again with positive normalized masses. Each base is strictly
between zero and one, both gains are positive, and neither floor is known.
If the aggregate readings agree at settings zero through twice r plus one,
the two sets of effective failure rates coincide. At each matched rate the
underlying depth probabilities agree; the gains and floors also agree. The
correspondence is by effective rate, not by observed depth labels. Thus the
integer clock analysis applies without presupposing a bound on the rival.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies independent
repetitions. The anonymous finite-prefix recovery is local. Proved here. -/
theorem recover (D F : Finset ℕ) (p v : ℕ → ℝ) (q t g h a b : ℝ)
    (qp : 0 < q) (ql : q < 1) (tp : 0 < t) (tl : t < 1) (gp : 0 < g) (hp : 0 < h)
    (pos : ∀ i ∈ D, 0 < i ∧ 0 < p i) (other : ∀ i ∈ F, 0 < i ∧ 0 < v i)
    (pn : ∑ i ∈ D, p i = 1) (vn : ∑ i ∈ F, v i = 1)
    (obs : ∀ j ≤ 2 * D.card + 1, reading D p q g a j = reading F v t h b j) :
    D.image (fun i => q^i)=F.image (fun i => t^i) ∧ g=h ∧ a=b ∧
      ∀ i ∈ D,∀ j ∈ F,q^i=t^j → p i=v j := by
  classical
  let A:=D.image (fun i => q^i); let B:=F.image (fun i => t^i)
  let l:=fun i => g*p i*(1-q^i); let r:=fun i => h*v i*(1-t^i)
  have card : A.card=D.card := card_image_of_injective D (pow_right_injective₀ qp ql.ne)
  have positive (S : Finset ℕ) (P : ℕ → ℝ) (Q G : ℝ) (po : 0<Q) (lt : Q<1) (gain : 0<G)
      (live : ∀ i ∈ S, 0 < i ∧ 0 < P i) x (xm : x ∈ S.image (fun i => Q^i)) :
      0<decoded Q (fun i => G*P i*(1-Q^i)) x := by
    obtain ⟨i,im,rfl⟩:=mem_image.mp xm; rw [decodeAt Q po lt]; have v:=live i im
    exact mul_pos (mul_pos gain v.2) (sub_pos.mpr (pow_lt_one₀ po.le lt v.1.ne'))
  have samples j (jm : j≤2*A.card) : (∑ x ∈ A,decoded q l x*x^j)=∑ x ∈ B,decoded t r x*x^j := by
    dsimp only [A,B]; rw [imageSum D q qp ql,imageSum F t tp tl,←diffs,←diffs]
    rw [obs j (by omega),obs (j+1) (by omega)]
  obtain ⟨ab,weights⟩:=support A B (decoded q l) (decoded t r)
    (positive D p q g qp ql gp pos) (positive F v t h tp tl hp other) samples
  have single i (im : i ∈ D) j (jm : j ∈ F) (eq : q^i=t^j) : g*p i=h*v j := by
    have w:=weights (q^i) (mem_image_of_mem _ im); rw [decodeAt q qp ql,eq,decodeAt t tp tl] at w
    have ne : 1-t^j≠0 := (sub_pos.mpr (pow_lt_one₀ tp.le tl (other j jm).1.ne')).ne'
    dsimp only [l,r] at w; rw [eq] at w; exact mul_right_cancel₀ ne w
  have transfer (S : Finset ℕ) (P : ℕ → ℝ) (Q : ℝ) (po : 0<Q) (lt : Q<1) :
      (∑ x ∈ S.image (fun k => Q^k),decoded Q P x)=∑ k ∈ S,P k := by
    simpa using imageSum S Q po lt P 0
  have scale : g=h := by
    have left:=transfer D (fun i => g*p i) q qp ql; have right:=transfer F (fun i => h*v i) t tp tl
    rw [←mul_sum,pn,mul_one] at left; rw [←mul_sum,vn,mul_one] at right
    rw [←left,←right]; change (∑ x ∈ A,_)=∑ x ∈ B,_; rw [←ab]; apply sum_congr rfl
    intro x xm; have ym : x ∈ B := ab ▸ xm; obtain ⟨i,im,ix⟩:=mem_image.mp xm
    obtain ⟨j,jm,jx⟩:=mem_image.mp ym
    rw [←ix,decodeAt q qp ql,ix,←jx,decodeAt t tp tl]; exact single i im j jm (ix.trans jx.symm)
  have base:=obs 0 (by omega); simp [reading,pn,vn,scale] at base
  refine ⟨ab,scale,by linarith,?_⟩; intro i im j jm eq
  have e:=single i im j jm eq; rw [scale] at e; exact mul_left_cancel₀ hp.ne' e

/-- **Every integer dilation gives a real interior clock and preserves all calibrated readings.**
Take a finite nonempty collection of natural depths, with arbitrary real
weights (in particular a probability law). Choose a positive integer multiplier.
Multiply every occupied
depth by it and replace an interior real failure base by its positive root
of that order. Assign the same mass to the corresponding new depth. Every
reading, with the same gain and floor, then agrees at *all* settings. For a
physical depth cap the dilated model is admissible exactly when the largest
original depth times the multiplier fits under that cap. Apply this to a
primitive profile to attain each permitted member of the clock fiber.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies repeated trials. The
physical clock construction is local. Proved here. -/
theorem attain (D : Finset ℕ) (nonempty : D.Nonempty) (p : ℕ → ℝ) (q g a : ℝ)
    (qp : 0 < q) (ql : q < 1) (k cap : ℕ) (kp : 0 < k) :
    ∃ t : ℝ, 0<t ∧ t<1 ∧ t^k=q ∧
      (∀ j,reading (D.image (fun d => d*k)) (fun d => p (d/k)) t g a j=reading D p q g a j) ∧
      ((∀ d ∈ D.image (fun d => d*k),d≤cap) ↔ D.max' nonempty*k≤cap) := by
  classical
  let t:=q^(1/(k:ℝ)); have kk : 0<(k:ℝ) := by exact_mod_cast kp
  have pos : 0<t := Real.rpow_pos_of_pos qp _
  have small : t<1 := Real.rpow_lt_one qp.le ql (by positivity)
  have root : t^k=q := by
    rw [←Real.rpow_natCast]; dsimp only [t]
    rw [←Real.rpow_mul qp.le,one_div_mul_cancel kk.ne',Real.rpow_one]
  refine ⟨t,pos,small,root,?_,?_⟩
  · intro j; dsimp only [reading]; rw [sum_image]
    · congr 2; apply sum_congr rfl; intro i _
      rw [Nat.mul_div_cancel _ kp,Nat.mul_comm i k,pow_mul,root]
    · intro i _ j _ e; exact Nat.eq_of_mul_eq_mul_right kp e
  · constructor
    · intro h; exact h _ (mem_image_of_mem _ (max'_mem ..))
    · intro bound v vm; obtain ⟨i,im,rfl⟩:=mem_image.mp vm
      exact (Nat.mul_le_mul_right k (le_max' _ _ im)).trans bound

/-- **Adding zero-depth runs can be offset by changing both the gain and the floor.**
Give a finite depth law with zero absent. Transfer a fraction c of its mass to
zero, with c strictly below one; a probabilistic transfer also needs c nonnegative.
Scale the remaining masses down by one minus c. Raising the common gain by
the reciprocal factor and lowering the floor by the new zero-depth signal
preserves every reading. The previous gain may be positive; there is no
nonnegativity restriction on the instrument floor.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite
randomization. The unreported zero-depth ambiguity is local. Proved here. -/
theorem zeroDepth (D : Finset ℕ) (no : 0 ∉ D) (p : ℕ → ℝ) (q g a c : ℝ) (less : c < 1)
    (j : ℕ) : reading (insert 0 D) (fun d => if d=0 then c else (1-c)*p d) q
      (g/(1-c)) (a-g*c/(1-c)) j=reading D p q g a j := by
  dsimp only [reading]; rw [sum_insert no]; simp only [ite_true,pow_zero,one_pow,mul_one]
  have eq : (∑ i ∈ D,(if i=0 then c else (1-c)*p i)*(q^i)^j)=
      (1-c)*∑ i ∈ D,p i*(q^i)^j := by
    rw [mul_sum]; apply sum_congr rfl; intro i im; have ne : i≠0 := fun h => no (h ▸ im)
    rw [ite_eq_right ne,mul_assoc]
  rw [eq]; field_simp [(sub_pos.mpr less).ne']; ring

end RetryDilations
