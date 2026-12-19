/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Address recovery with a shared double-puncture survey

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan describes polynomial evaluation codes. The real-knot
survey reads the factors gained when interpolation nodes are removed, with unknown site
throughput.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.OneDoublePunctureAddressCalibration

/-- **Coefficient registers after deleting either anchor and then both.** Deleting
an interpolation node at $a$ multiplies a surviving barycentric coefficient by
$x-a$. The unknown site response $v$ includes the unpunctured coefficient. The
three surveys have separate gains. A zero at a deleted address is a placeholder.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan describes finite-field polynomial evaluation codes. Here
real addresses are inferred from independently scaled puncture surveys, rather than polynomial
symbols. -/
def scans (x a b v g h k : ℝ) :=
  (v*g*(x-a),v*h*(x-b),v*k*(x-a)*(x-b))

/-- **One double puncture registers the two single-anchor surveys.**
With positive survey gains and nonzero site multipliers, two distinct surviving sites besides
the anchors suffice. All knots then undergo one affine change; the site multipliers change by
one common factor. The two single gains and the double gain compensate, respectively, one and
two powers of the address scale. The example shows why just one site surviving both removals
need not do.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan evaluates polynomial messages at field addresses. This
blind calibration uses the change in interpolation weights after puncturing addresses. -/
theorem calibrate {I : Type*} (x X v V : I → ℝ) (a b i j : I) (g h k G H K : ℝ)
    (pos : 0 < g ∧ 0 < h ∧ 0 < k ∧ 0 < G ∧ 0 < H ∧ 0 < K) (live : ∀ s, v s ≠ 0)
    (apart : x a ≠ x b ∧ x i ≠ x a ∧ x i ≠ x b ∧ x j ≠ x a ∧ x j ≠ x b ∧ x i ≠ x j) :
    ((∀ s,scans (x s) (x a) (x b) (v s) g h k=scans (X s) (X a) (X b) (V s) G H K) ↔
      ∃ r>0,∃ z>0,∃ d : ℝ,(∀ s,X s=r*x s+d ∧ V s=z*v s) ∧
        z*G*r=g ∧ z*H*r=h ∧ z*K*r^2=k) ∧
      (let x : Fin 3 → ℝ := ![0,1,2]; let y : Fin 3 → ℝ := ![0,1,3]
       let V : Fin 3 → ℝ := ![2,3/2,1]
       (∀ s,scans (x s) 0 1 1 1 1 1=scans (y s) 0 1 (V s) (2/3) (1/2) (1/3)) ∧
         ¬∃ r d : ℝ,∀ s,y s=r*x s+d) := by
  obtain ⟨pg,ph,pk,pG,pH,pK⟩ := pos
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro obs; have eq s := Prod.mk.inj (obs s); have e1 s := (eq s).1
    have e2 s := (Prod.mk.inj (eq s).2).1; have e3 s := (Prod.mk.inj (eq s).2).2
    let l := k*H/(h*K); let r := k*G/(g*K)
    have pl : 0<l := div_pos (mul_pos pk pH) (mul_pos ph pK)
    have pr : 0<r := div_pos (mul_pos pk pG) (mul_pos pg pK)
    have left s (ne : x s ≠ x b) : X s-X a=l*(x s-x a) := by
      dsimp only [l]; field_simp [ph.ne',pK.ne']
      apply mul_right_cancel₀ (mul_ne_zero (live s) (sub_ne_zero.mpr ne))
      linear_combination K*(X s-X a)*e2 s-H*e3 s
    have right s (ne : x s ≠ x a) : X s-X b=r*(x s-x b) := by
      dsimp only [r]; field_simp [pg.ne',pK.ne']
      apply mul_right_cancel₀ (mul_ne_zero (live s) (sub_ne_zero.mpr ne))
      linear_combination K*(X s-X b)*e1 s-G*e3 s
    obtain ⟨ab,ia,ib,ja,jb,ij⟩ := apart
    have scale : l=r := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr ij)
      linear_combination right i ia-right j ja-left i ib+left j jb
    have offsets : X b-X a=r*(x b-x a) := by
      have w := left i ib; rw [scale] at w; linear_combination w-right i ia
    have form s : X s=r*x s+(X a-r*x a) := by
      by_cases same : x s=x a
      · have w := left s (by rwa [same]); rw [scale] at w; linear_combination w
      · linear_combination right s same+offsets
    let z := g/(G*r); have pz : 0<z := div_pos pg (mul_pos pG pr)
    have A : z*G*r=g := by dsimp only [z]; field_simp
    have B : z*H*r=h := by
      have e := scale; dsimp only [l,r] at e; field_simp at e
      dsimp only [z]; field_simp; nlinarith only [e,mul_pos pk pK]
    have C : z*K*r^2=k := by dsimp only [z,r]; field_simp
    have site s : V s=z*v s := by
      by_cases same : x s=x a
      · have w := e2 s; rw [form s,form b] at w
        apply mul_right_cancel₀ (mul_ne_zero (mul_pos pH pr).ne'
          (sub_ne_zero.mpr (by rwa [same] : x s≠x b)))
        linear_combination -w-v s*(x s-x b)*B
      · have w := e1 s; rw [form s,form a] at w
        apply mul_right_cancel₀ (mul_ne_zero (mul_pos pG pr).ne' (sub_ne_zero.mpr same))
        linear_combination -w-v s*(x s-x a)*A
    exact ⟨r,pr,z,pz,_,fun s ↦ ⟨form s,site s⟩,A,B,C⟩
  · rintro ⟨r,_,z,_,d,form,A,B,C⟩ s
    dsimp only [scans]; rw [(form s).1,(form a).1,(form b).1,(form s).2,←A,←B,←C]
    congr 1 <;> ring_nf
  · intro x y V; constructor
    · intro s; fin_cases s <;> norm_num [scans,x,y,V]
    · rintro ⟨r,d,h⟩; have a := h 0; have b := h 1; have c := h 2; norm_num [x,y] at a b c; linarith

end MathlibExt.InformationTheory.OneDoublePunctureAddressCalibration
