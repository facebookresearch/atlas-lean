/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace ReciprocalPlane
open Function Filter Height Polynomial
open scoped Topology
noncomputable section
public abbrev V := Fin 3→ℚ
/-- Reciprocal-plane inversion in homogeneous coordinates. -/
public def I {R : Type*} [CommRing R] (v : Fin 3
    → R) : Fin 3→R := ![v 1 * v 2, v 2 * v 0, v 0 * v 1]
public def torus (v : V) := ∀ i,v i≠0
private lemma twice (v : V) : I (I v)=(v 0*v 1*v 2) • v := by
  funext i; fin_cases i <;> dsimp [I] <;> ring
private lemma upper (v : V) : logHeight (I v)≤2*logHeight v := by
  let f : Fin 3→Fin 3 := ![1,2,0]; let g : Fin 3→Fin 3 := ![2,0,1]
  have e : I v=(v ∘ f)*(v ∘ g) := by funext i; fin_cases i <;> rfl
  rw [e]; linarith [logHeight_mul_le (v ∘ f) (v ∘ g),logHeight_comp_le f v,logHeight_comp_le g v]
private lemma lower (v : V) (nz : torus v) : logHeight v≤2*logHeight (I v) := by
  have h := upper (I v)
  rw [twice,logHeight_smul_eq_logHeight _ (mul_ne_zero (mul_ne_zero (nz _) (nz _)) (nz _))] at h
  exact h
/-- Parameter for lines of slope k+2, with sample number m+1. -/
public def n (k m : ℕ) := (k+1)*(m+1)
public def point {R : Type*} [CommRing R] (x z : R) : Fin 3→R := ![x,x+1,z]
public def sample (k m : ℕ) : V := point (n k m:ℚ) ((k+2:ℕ)*(n k m:ℚ)+1)
private lemma gcd3 (a b c : ℕ) : Finset.univ.gcd (![(a:ℤ),(b:ℤ),(c:ℤ)]:Fin 3→ℤ)=(a.gcd
    (b.gcd c):ℤ) := by
  rw [show (Finset.univ:Finset (Fin 3))={0,1,2} by decide]
  simp [←Int.coe_gcd,Int.gcd_eq_natAbs,Int.normalize_natCast]
private lemma max3 (a b c : ℕ) : (⨆ i : Fin 3,|(![(a:ℤ),(b:ℤ),(c:ℤ)]:Fin 3→ℤ) i|)=((max a
    (max b c):ℕ):ℤ) := by
  push_cast; apply le_antisymm
  · apply ciSup_le; intro i; fin_cases i <;> simp
  · apply max_le
    · exact Finite.le_ciSup_of_le 0 (by simp)
    · exact max_le (Finite.le_ciSup_of_le 1 (by simp)) (Finite.le_ciSup_of_le 2 (by simp))
private lemma ht3 (a b c : ℕ) (hp : a.gcd (b.gcd c) = 1) : mulHeight (![(a:ℚ), (b:ℚ),
    (c:ℚ)]:V)=(max a (max b c):ℕ) := by
  let v : Fin 3→ℤ := ![a,b,c]; have eq : (Int.cast:ℤ→ℚ) ∘ v=![↑a,↑b,↑c] := by
    funext i; fin_cases i <;> simp [v]
  have g : Finset.univ.gcd v=1 := (gcd3 ..).trans (by rw [hp]; rfl)
  have h := Rat.mulHeight_eq_max_abs_of_gcd_eq_one g; rw [eq,max3] at h; exact_mod_cast h
private lemma heights (k m : ℕ) : mulHeight (sample k m)=((k+2)*n k m+1:ℕ) ∧
    mulHeight (I (sample k m))=((n k m+1)*((k+2)*n k m+1):ℕ) := by
  let a := n k m; let b := a+1; let c := (k+2)*a+1
  have ab : a.Coprime b := by simp [b]
  have ac : a.Coprime c := by simp [c]
  have bc : b.Coprime c := by
    apply Nat.isCoprime_iff_coprime.mp; refine ⟨1-(k+2:ℤ)*(m+1),m+1,?_⟩; dsimp [b,c,a,n]; ring
  have nz : 0<a := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have abLe : a≤b := Nat.le_succ _; have bcLe : b≤c := by dsimp [b,c]; nlinarith
  have h := ht3 a b c (by rw [bc.gcd_eq_one,Nat.gcd_one_right])
  have hi := ht3 (b*c) (a*c) (a*b) (by rw [Nat.gcd_mul_left,bc.symm.gcd_eq_one,Nat.mul_one,
    (ab.mul_right ac).symm.gcd_eq_one])
  rw [max_eq_right bcLe,max_eq_right (abLe.trans bcLe)] at h
  rw [max_eq_left (Nat.mul_le_mul_left a bcLe),max_eq_left (Nat.mul_le_mul_right c abLe)] at hi
  have vec : sample k m=![↑a,↑b,↑c] := by funext i; fin_cases i <;> simp [sample,point,a,b,c]
  rw [vec]; refine ⟨h,?_⟩; have e : I (![↑a,↑b,↑c]:V)=![↑(b*c),↑(a*c),↑(a*b)] := by
    funext i; fin_cases i <;> simp [I,mul_comm]
  rw [e]; exact hi
private lemma ratio (k : ℕ) : Tendsto (fun m => logHeight (I (sample k m))/logHeight
    (sample k m)) atTop (𝓝 2) := by
  let b (m : ℕ) : ℝ := n k m+1; let c (m : ℕ) : ℝ := ((k+2:ℕ):ℝ)*n k m+1
  have hn (m) : 0<n k m := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have le (m) : b m≤c m := by
    dsimp [b,c]; exact_mod_cast (show n k m+1≤(k+2)*n k m+1 by nlinarith [Nat.zero_le (k*n k m)])
  have bp (m) : 0<b m := by dsimp [b]; positivity
  have cp (m) : 1<c m := by
    dsimp [c]; exact_mod_cast (show 1<(k+2)*n k m+1 by nlinarith [hn m,Nat.zero_le (k*n k m)])
  have grow : Tendsto c atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R:=ℝ))
    intro m; dsimp [c]
    have z : m≤(k+2)*n k m+1 := by
      dsimp [n]; nlinarith [Nat.zero_le (k*m),Nat.zero_le (k*k*m)]
    exact_mod_cast z
  have dl (m) : Real.log (c m)-Real.log (b m)≤Real.log (k+2:ℕ) := by
    have e : c m≤((k+2:ℕ):ℝ)*b m := by dsimp [c,b]; push_cast; nlinarith
    have h := Real.log_le_log (zero_lt_one.trans (cp m)) e
    rw [Real.log_mul (by positivity) (bp m).ne'] at h; linarith
  have van : Tendsto (fun m => Real.log (k+2:ℕ)/Real.log (c m)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp grow)
  have eq (m) : logHeight (sample k m)=Real.log (c m) ∧ logHeight (I (sample k m))=Real.log
    (b m)+Real.log (c m) := by
    rw [logHeight_eq_log_mulHeight,logHeight_eq_log_mulHeight,(heights k m).1,(heights k m).2]
    dsimp [b,c]; push_cast; rw [Real.log_mul (by positivity) (by positivity)]; exact ⟨rfl,rfl⟩
  have low := (tendsto_const_nhds (x:=(2:ℝ))).sub van
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using low) tendsto_const_nhds
  · apply Filter.Eventually.of_forall; intro m; rw [(eq m).1,(eq m).2]
    have hp := Real.log_pos (cp m); have d := dl m; push_cast at d; field_simp; linarith
  · apply Filter.Eventually.of_forall; intro m; rw [(eq m).1,(eq m).2]
    apply (div_le_iff₀ (Real.log_pos (cp m))).mpr; linarith [Real.log_le_log (bp m) (le m)]
/-- A polynomial tested on the two affine parameters X and Z in [X:X+1:Z]. -/
public abbrev Bivar := (ℚ[X])[X]
public def value (q : Bivar) (x z : ℚ) := q.eval₂ (evalRingHom x) z
private lemma infiniteZeros (f : ℚ[X]) (g : ℕ → ℚ) (inj : Injective g) (h : ∀ m, f.eval
    (g m) = 0) : f = 0 :=
  f.eq_zero_of_infinite_isRoot ((Set.infinite_range_of_injective inj).mono (by
    rintro _ ⟨i,rfl⟩; exact h i))
private lemma subst (q : Bivar) (k x : ℚ) : (q.eval (C k*X+1)).eval x=value q x (k*x+1) := by
  change evalRingHom x (q.eval (C k*X+1))=_; rw [←Polynomial.eval₂_hom]; simp [value]
private lemma dense (q : Bivar) (bound : ℕ → ℕ) (h : ∀ k m, bound k ≤ m → value q (n k m)
    ((k + 2 : ℕ) * (n k m : ℚ) + 1) = 0) : q = 0 := by
  have along (k : ℕ) : q.eval (C ((k+2:ℕ):ℚ)*X+1)=0 := by
    let g (m : ℕ) : ℚ := n k (m+bound k)
    apply infiniteZeros _ g
    · intro a b eq; dsimp [g,n] at eq; norm_cast at eq
      have z := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) eq; omega
    · intro m; have hh := h k (m+bound k) (by omega); rw [subst]; exact hh
  have atx (x : ℚ) (nz : x≠0) : q.map (evalRingHom x)=0 := by
    let g (k : ℕ) : ℚ := (k+2:ℕ)*x+1; apply infiniteZeros _ g
    · intro a b h; dsimp [g] at h
      have e : ((a+2:ℕ):ℚ)=((b+2:ℕ):ℚ) := mul_right_cancel₀ nz (add_right_cancel h)
      exact_mod_cast Nat.add_right_cancel (by exact_mod_cast e)
    · intro k; have e := congrArg (Polynomial.eval x) (along k); rw [subst] at e
      simpa [g,value,Polynomial.eval₂_eq_eval_map] using e
  apply AddMonoidAlgebra.ext; ext1 j; change q.coeff j=0
  apply infiniteZeros _ (fun t : ℕ => (t+1:ℕ))
  · intro a b e; change ((a+1:ℕ):ℚ)=((b+1:ℕ):ℚ) at e
    exact Nat.add_right_cancel (show a+1=b+1 by exact_mod_cast e)
  · intro m; have e := congrArg (fun p : ℚ[X] => p.coeff j) (atx (m+1:ℕ) (by positivity))
    simpa using e
end
end ReciprocalPlane
open ReciprocalPlane Height Filter
open scoped Topology

/-- **Sharp height expansion on rational lines under reciprocal plane inversion.**
For I[X:Y:Z]=[YZ:ZX:XY] on XYZ≠0, applying I twice multiplies all coordinates by XYZ.
Consequently h(P)/2≤h(I(P))≤2h(P), where h is logarithmic projective height.
For k≥2, m≥1 put n=(k−1)m. The integers n,n+1,kn+1 are pairwise coprime. Thus
A=[n:n+1:kn+1] has multiplicative height kn+1, and I(A) has height (n+1)(kn+1).
As m increases with k fixed, h(I(A))/h(A) tends to 2; starting at I(A) gives the reciprocal
ratio tending to 1/2. The lines Z=(k−1)X+Y are distinct. Even after discarding a finite prefix
on each line the samples are Zariski dense, as is their image under the torus involution.
Hence the limiting lower factor 1/2 cannot be improved by deleting a proper closed subset.

Source: J. H. Silverman, *Geometry and Arithmetic of Dominant Rational Self-Maps of Projective
Space*, [slides 9–10](https://www.math.brown.edu/johsilve/Presentations/Japan2011.pdf#page=13).
The explicit coprime witnesses prove sharpness for the rational projective plane. -/
public theorem sharp_height_expansion_on_rational_lines_under_reciprocal_plane_inversion :
    (∀ v : V,torus v → I (I v)=(v 0*v 1*v 2) • v ∧ logHeight v≤2*logHeight (I v) ∧ logHeight
      (I v)≤2*logHeight v) ∧
    (∀ k m : ℕ,mulHeight (sample k m)=((k+2)*n k m+1:ℕ) ∧ mulHeight (I (sample k m))=((n k
      m+1)*((k+2)*n k m+1):ℕ)) ∧
    (∀ k : ℕ,Tendsto (fun m => logHeight (I (sample k m))/logHeight (sample k m)) atTop (𝓝 2) ∧
      Tendsto (fun m => logHeight (sample k m)/logHeight (I (sample k m))) atTop (𝓝 (1/2))) ∧
    (∀ (q : Bivar) (bound : ℕ→ℕ),(∀ k m,bound k≤m → value q (n k m) ((k+2:ℕ)*(n k m:ℚ)+1)=0) →
      q=0) := by
  refine ⟨fun v h => ⟨twice v,lower v h,upper v⟩,heights,fun k => ⟨ratio k,?_⟩,dense⟩
  simpa [one_div] using (ratio k).inv₀ (by norm_num)
end MetaMathlibExt
