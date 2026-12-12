/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
/-- Squared distance from a point to the lattice point $a+b\omega$. -/
public def halfIntegralDistance (D x y : ℝ) (m n : ℤ) :=
  (x-((m:ℝ)+(n:ℝ)/2))^2+(y-(n:ℝ)*Real.sqrt D/2)^2
private abbrev Q (D u v : ℝ) := (u+v/2)^2+D*v^2/4
private abbrev A (D : ℝ) := (D+1)/(4*D)
private abbrev B (D : ℝ) := (D-1)/(2*D)
private abbrev R (D : ℝ) := (D+1)^2/(16*D)
private abbrev deep (D u v : ℝ) := ∀ m n : ℤ,R D≤Q D (u-m) (v-n)
private lemma coords (D u v : ℝ) (hd : 0 ≤ D) (m n : ℤ) :
    halfIntegralDistance D (u+v/2) (v*Real.sqrt D/2) m n = Q D (u-m) (v-n) := by
  dsimp [halfIntegralDistance,Q]; linear_combination ((v-(n:ℝ))^2/4)*Real.sq_sqrt hd
private lemma centerBound (D : ℝ) (hd : 3 ≤ D) : deep D (A D) (B D) := by
  intro m n; have hn : D≠0 := by linarith
  have eq : 4*(Q D (A D-m) (B D-n)-R D) = (2*(m:ℝ)+n-1)^2+((n:ℝ)-1)*(D*n+1) := by
    dsimp [Q,A,B,R]; field_simp; ring
  by_cases nz : n=0
  · subst n; simp only [Int.cast_zero] at eq ⊢; rcases (show m≤0 ∨ 1≤m by omega) with h|h
    · have hm : (m:ℝ)≤0 := by exact_mod_cast h
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hm (by linarith : (m:ℝ)-1≤0)]
    · have hm : (1:ℝ)≤m := by exact_mod_cast h
      nlinarith [mul_nonneg (by linarith : 0≤(m:ℝ)) (by linarith : 0≤(m:ℝ)-1)]
  · rcases (show n≤ -1 ∨ 1≤n by omega) with h|h
    · have nr : (n:ℝ)≤-1 := by exact_mod_cast h
      have k : D*n+1≤0 := by nlinarith [mul_nonneg (by linarith : 0≤D) (by linarith : 0≤-1-(n:ℝ))]
      nlinarith [sq_nonneg (2*(m:ℝ)+n-1),mul_nonneg_of_nonpos_of_nonpos (by linarith : (n:ℝ)-1≤0) k]
    · have nr : (1:ℝ)≤n := by exact_mod_cast h
      have k : 0≤D*n+1 := by positivity
      nlinarith [sq_nonneg (2*(m:ℝ)+n-1),mul_nonneg (by linarith : 0≤(n:ℝ)-1) k]
private lemma tri (D u v : ℝ) (h : 3 ≤ D) (hu : 0 ≤ u) (hv : 0 ≤ v) (sum : u + v ≤ 1) :
    (∃ m n : ℤ,Q D (u-m) (v-n)<R D) ∨ (u=A D ∧ v=B D) := by
  by_cases e : ∃ m n : ℤ,Q D (u-m) (v-n)<R D
  · exact Or.inl e
  right; push Not at e
  have a := e 0 0; have b := e 1 0; have c := e 0 1
  norm_num only [Int.cast_zero,Int.cast_one,sub_zero] at a b c
  have dn : D≠0 := by linarith
  have E : (1-u-v)*Q D u v+u*Q D (u-1) v+v*Q D u (v-1)=R D-Q D (u-A D) (v-B D) := by
    dsimp [Q,A,B,R]; field_simp; ring
  have le : Q D (u-A D) (v-B D) ≤ 0 := by
    nlinarith only [E,mul_nonneg (by linarith : 0≤1-u-v) (sub_nonneg.mpr a),
      mul_nonneg hu (sub_nonneg.mpr b),mul_nonneg hv (sub_nonneg.mpr c)]
  dsimp only [Q] at le
  have vb : v-B D=0 := by
    by_contra ne
    nlinarith [mul_pos (by linarith : 0<D) (sq_pos_of_ne_zero ne),sq_nonneg (u-A D+(v-B D)/2)]
  rw [vb] at le
  simp only [zero_div,add_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero] at le
  exact ⟨by nlinarith [sq_nonneg (u-A D)],sub_eq_zero.mp vb⟩
private abbrev orbit (D u v : ℝ) := ∃ i j : ℤ,
  (u=i+A D ∧ v=j+B D) ∨ (u=i-A D ∧ v=j-B D)
private lemma reduce (D u v : ℝ) (hd : 3 ≤ D) :
    (∃ m n : ℤ,Q D (u-m) (v-n)<R D) ∨ orbit D u v := by
  let i := ⌊u⌋; let j := ⌊v⌋; let x := u-i; let y := v-j
  have hx : 0≤x := sub_nonneg.mpr (Int.floor_le _); have hy : 0≤y := sub_nonneg.mpr (Int.floor_le _)
  have x1 : x<1 := Int.fract_lt_one u
  have y1 : y<1 := Int.fract_lt_one v
  by_cases side : x+y≤1
  · rcases tri D x y hd hx hy side with ⟨a,b,h⟩|⟨h,g⟩
    · left; refine ⟨i+a,j+b,?_⟩; push_cast; convert h using 2 <;> dsimp [x,y] <;> ring
    · exact Or.inr ⟨i,j,Or.inl ⟨by dsimp [x] at h; linarith,by dsimp [y] at g; linarith⟩⟩
  · rcases tri D (1-x) (1-y) hd (by linarith) (by linarith) (by linarith) with ⟨a,b,h⟩|⟨h,g⟩
    · left; refine ⟨i+1-a,j+1-b,?_⟩; push_cast; convert h using 1; dsimp [Q,x,y]; ring
    · right; refine ⟨i+1,j+1,Or.inr ⟨?_,?_⟩⟩ <;> push_cast
      · dsimp [x] at h; linarith
      · dsimp [y] at g; linarith
private lemma orbitFacts (D u v : ℝ) (hd : 3 ≤ D) (e : orbit D u v) :
    deep D u v ∧ ∃ m n : ℤ,Q D (u-m) (v-n)=R D := by
  have hn : D≠0 := by linarith
  have at0 : Q D (A D) (B D)=R D := by dsimp [Q,A,B,R]; field_simp; ring
  rcases e with ⟨i,j,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> constructor
  · intro m n; convert centerBound D hd (m-i) (n-j) using 2 <;> push_cast <;> ring
  · exact ⟨i,j,by simpa using at0⟩
  · intro m n; convert centerBound D hd (i-m) (j-n) using 1; push_cast; dsimp only [Q]; ring_nf
  · exact ⟨i,j,by convert at0 using 1; dsimp only [Q]; ring⟩
private lemma cart (D : ℝ) (hd : 3 ≤ D) (x y : ℝ) :
    (∃ m n : ℤ, halfIntegralDistance D x y m n ≤ R D) ∧
    ((∀ m n : ℤ,R D≤halfIntegralDistance D x y m n) ↔
      ∃ i j : ℤ, (x=(i:ℝ)+(j:ℝ)/2+1/2 ∧ y=j*Real.sqrt D/2+(D-1)/(4*Real.sqrt D)) ∨
        (x=(i:ℝ)+(j:ℝ)/2-1/2 ∧ y=j*Real.sqrt D/2-(D-1)/(4*Real.sqrt D))) := by
  have pos : 0<D := by linarith
  have root := Real.sq_sqrt pos.le; have rn := (Real.sqrt_pos.mpr pos).ne'
  let u := x-y/Real.sqrt D; let v := 2*y/Real.sqrt D
  have xx : u+v/2=x := by dsimp [u,v]; ring
  have yy : v*Real.sqrt D/2=y := by dsimp [v]; field_simp
  have dist (m n : ℤ) : halfIntegralDistance D x y m n=Q D (u-m) (v-n) := by
    conv_lhs => rw [← xx,← yy]; exact coords _ _ _ pos.le _ _
  simp_rw [dist]; have red := reduce D u v hd; constructor
  · rcases red with ⟨m,n,h⟩|o
    · exact ⟨m,n,h.le⟩
    · obtain ⟨m,n,g⟩ := (orbitFacts _ _ _ hd o).2; exact ⟨m,n,g.le⟩
  · have equiv : deep D u v ↔ orbit D u v :=
      ⟨fun h ↦ red.resolve_left (by rintro ⟨m,n,l⟩; exact (h m n).not_gt l),
        fun o ↦ (orbitFacts D u v hd o).1⟩
    rw [show (∀ m n : ℤ,R D≤Q D (u-m) (v-n)) ↔ orbit D u v from equiv]
    apply exists_congr; intro i; apply exists_congr; intro j
    have X : A D+B D/2=1/2 := by dsimp [A,B]; field_simp; ring
    have Y : B D*Real.sqrt D/2=(D-1)/(4*Real.sqrt D) := by dsimp [B]; field_simp; rw [root]; ring
    constructor <;> rintro (⟨h,g⟩|⟨h,g⟩)
    · left; constructor <;> linarith [congrArg (fun z ↦ z*Real.sqrt D/2) g]
    · right; constructor <;> linarith [congrArg (fun z ↦ z*Real.sqrt D/2) g]
    · left; have gv : v=j+B D := by apply (mul_right_injective₀ rn); linarith
      exact ⟨by linarith,gv⟩
    · right; have gv : v=j-B D := by apply (mul_right_injective₀ rn); linarith
      exact ⟨by linarith,gv⟩

/-- **The covering radius and deepest holes of a half-integral quadratic lattice.**
For $D\ge3$ and the lattice $\mathbb Z+\mathbb Z\omega$ with $\omega=(1+\sqrt{-D})/2$, the
squared covering radius equals $(D+1)^2/(16D)$. The points farthest from the lattice are precisely
the translates of the two opposite circumcenters. The proof applies to any real D at least
three, hence in particular to the half-integral bases of imaginary quadratic integer rings.

Source: P. L. Clark, *Number Theory: A Contemporary Introduction*, Chapter 13 §2.3,
Example 13.22, pp. 172–173,
<https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=172>.
The integral basis is the printed example. The sharp radius and equality cases are derived. -/
public theorem half_integral_quadratic_lattice_covering_radius_and_deep_holes (D : ℝ) (hd : 3 ≤ D) :
    let q := (D+1)^2/(16*D); let h := (D-1)/(4*Real.sqrt D)
    IsLeast {s : ℝ | ∀ x y : ℝ,∃ m n : ℤ,halfIntegralDistance D x y m n≤s} q ∧
    (∀ x y : ℝ, (∀ m n : ℤ,q≤halfIntegralDistance D x y m n) ↔
      ∃ i j : ℤ,(x=(i:ℝ)+(j:ℝ)/2+1/2 ∧ y=j*Real.sqrt D/2+h) ∨
        (x=(i:ℝ)+(j:ℝ)/2-1/2 ∧ y=j*Real.sqrt D/2-h)) ∧
    (¬∃ i j : ℤ,(1/2:ℝ)=(i:ℝ)+(j:ℝ)/2-1/2 ∧ h=j*Real.sqrt D/2-h) := by
  have hcenter := (cart D hd (1/2) ((D-1)/(4*Real.sqrt D))).2.mpr
    ⟨0,0,Or.inl ⟨by norm_num,by norm_num⟩⟩
  refine ⟨⟨fun x y ↦ (cart D hd x y).1,?_⟩,fun x y ↦ (cart D hd x y).2,?_⟩
  · intro s hs; obtain ⟨m,n,e⟩ := hs (1/2) ((D-1)/(4*Real.sqrt D)); exact (hcenter m n).trans e
  · rintro ⟨i,j,_,h⟩; have sq := Real.sq_sqrt (by linarith : 0≤D)
    have nz := (Real.sqrt_pos.mpr (by linarith : 0<D)).ne'
    field_simp at h; have eq : (j:ℝ)*D = D-1 := by nlinarith [congrArg (fun z ↦ (j:ℝ)*z) sq]
    rcases (show j≤0 ∨ j≥1 by omega) with j0|j1
    · have j' : (j:ℝ)≤0 := by exact_mod_cast j0
      nlinarith [mul_nonpos_of_nonpos_of_nonneg j' (by linarith : 0≤D)]
    · have j' : (1:ℝ)≤j := by exact_mod_cast j1
      nlinarith [mul_nonneg (sub_nonneg.mpr j') (by linarith : 0≤D)]

end
end MetaMathlibExt
