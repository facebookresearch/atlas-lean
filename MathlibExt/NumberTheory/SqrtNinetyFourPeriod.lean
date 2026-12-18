/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.ContinuedFractions.Computation.Translations
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# The regular continued fraction for the square root of ninety-four

## References

* J. S. Milne, *Algebraic Number Theory*, version 3.08, worked real quadratic example.
-/

namespace GenContFract
private noncomputable abbrev r := Real.sqrt 94
private def m : Fin 16 → ℤ := ![9,4,8,7,2,8,7,8,8,7,8,2,7,8,4,9]
private def d : Fin 16 → ℤ := ![13,6,5,9,10,3,15,2,15,3,10,9,5,6,13,1]
private def digit : Fin 16 → ℤ := ![1,2,3,1,1,5,1,8,1,5,1,1,3,2,1,18]
private def continuant : ℕ → ℤ × ℤ
  | 0 => ⟨1,0⟩
  | 1 => ⟨9,1⟩
  | n+2 => (digit (Fin.ofNat 16 n)*(continuant (n+1)).1+(continuant n).1,
      digit (Fin.ofNat 16 n)*(continuant (n+1)).2+(continuant n).2)
private noncomputable def u (j : Fin 16) : ℝ := (r+m j)/d j
private lemma sq94 : r^2=94 := Real.sq_sqrt (by norm_num)
private lemma bounds94 : 9<r ∧ r<10 := by constructor <;> nlinarith [sq94,Real.sqrt_nonneg 94]
private lemma data94 : ∀ j : Fin 16, 0<d j ∧ digit j*d j ≤ 9+m j ∧
    10+m j ≤ (digit j+1)*d j ∧ m (j+1)=digit j*d j-m j ∧
    d j*d (j+1)=94-m (j+1)^2 := by decide +kernel
private lemma floor94 (j : Fin 16) : ⌊u j⌋ = digit j := by
  obtain ⟨hd,hl,hu,-⟩ := data94 j
  rw [Int.floor_eq_iff]; dsimp [u]
  have H : (0:ℝ)<d j := by exact_mod_cast hd
  rw [le_div_iff₀ H,div_lt_iff₀ H]; constructor
  · have : (digit j:ℝ)*d j ≤ 9+m j := by exact_mod_cast hl
    linarith [bounds94.1]
  · have : (10:ℝ)+m j ≤ (digit j+1:ℤ)*d j := by exact_mod_cast hu
    push_cast at this; linarith [bounds94.2]
private lemma step94 (j : Fin 16) : Int.fract (u j) * u (j+1)=1 := by
  obtain ⟨hd,_,_,hm,he⟩ := data94 j
  have hd' := (data94 (j+1)).1
  have H : (m (j+1):ℝ)=digit j*d j-m j := by exact_mod_cast hm
  have E : (d j:ℝ)*d (j+1)=94-(m (j+1):ℝ)^2 := by exact_mod_cast he
  rw [Int.fract,floor94]; dsimp [u]; field_simp
  linear_combination sq94 - E + (r+m (j+1))*H

/-- **The period and fifteenth convergent of the continued fraction for the square root of 94.**
The regular continued fraction of $\sqrt{94}$ has integer part $9$. Its tail repeats the sixteen
partial quotients $1,2,3,1,1,5,1,8,1,5,1,1,3,2,1,18$, and no shorter positive shift preserves that
tail. Counting from convergent zero, its fifteenth convergent is $2143295/221064$, a Pell solution
of norm one.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), version 3.08, p. 91, displays the partial quotients, suggests period sixteen, and gives the convergent and its norm. The least-period certification is derived here. -/
public theorem sqrt_ninety_four_period_and_convergent :
    let g := GenContFract.of (Real.sqrt 94)
    let digits : Fin 16 → ℤ := ![1,2,3,1,1,5,1,8,1,5,1,1,3,2,1,18]
    g.h = 9 ∧ (∀ n : ℕ, g.s.get? n = some ⟨1,(digits (Fin.ofNat 16 n) : ℝ)⟩) ∧
    (∀ k : ℕ, (∀ n, g.s.get? (n+k) = g.s.get? n) ↔ 16 ∣ k) ∧
    g.convs 15 = 2143295 / 221064 ∧ (2143295 : ℤ)^2 - 94*221064^2 = 1 := by
  intro g digits
  have fl : ⌊r⌋=9 := Int.floor_eq_iff.mpr (by norm_num; exact ⟨bounds94.1.le,bounds94.2⟩)
  have gh : g.h=9 := by change ((⌊r⌋:ℤ):ℝ)=9; rw [fl]; rfl
  have first : Int.fract r * u 0 = 1 := by
    rw [Int.fract,fl]; change (r-9)*((r+9)/13)=1; nlinarith [sq94]
  have stream (n : ℕ) :
      IntFractPair.stream r (n+1)=some (IntFractPair.of (u (Fin.ofNat 16 n))) := by
    induction n with
    | zero =>
      have nz : Int.fract r ≠ 0 := fun e => by rw [e,zero_mul] at first; norm_num at first
      rw [IntFractPair.stream_succ_of_some (IntFractPair.stream_zero r) nz]
      congr 2; exact inv_eq_of_mul_eq_one_right first
    | succ n ih =>
      let j := (Fin.ofNat 16 n)
      have hs := step94 j
      have nz : Int.fract (u j) ≠ 0 := fun e => by rw [e,zero_mul] at hs; norm_num at hs
      have eqj : Fin.ofNat 16 (n+1)=j+1 := Fin.ext (by change (n+1)%16=(n%16+1)%16; omega)
      rw [IntFractPair.stream_succ_of_some ih nz,eqj]
      congr 2; exact inv_eq_of_mul_eq_one_right hs
  have tail (n : ℕ) : g.s.get? n=some ⟨1,(digit (Fin.ofNat 16 n):ℝ)⟩ := by
    have H := get?_of_eq_some_of_succ_get?_intFractPair_stream (stream n)
    simpa only [IntFractPair.of,floor94] using H
  refine ⟨gh,tail,?_,?_,by norm_num⟩
  · intro k; constructor
    · intro h
      have he := h 15; rw [tail,tail] at he
      have hdig : digit (Fin.ofNat 16 (15+k))=18 := by
        have he' := congrArg (Option.map Pair.b) he
        have hx : (digit (Fin.ofNat 16 (15+k)):ℝ) = (digit (Fin.ofNat 16 15):ℝ) :=
          Option.some.inj he'
        exact_mod_cast hx
      have unique : ∀ j : Fin 16, digit j = 18 → j = 15 := by decide +kernel
      have hj := congrArg Fin.val (unique _ hdig)
      change (15+k)%16=15 at hj; omega
    · rintro ⟨e,rfl⟩ n; rw [tail,tail]
      rw [show Fin.ofNat 16 (n+16*e)=Fin.ofNat 16 n by
        apply Fin.ext; change (n+16*e)%16=n%16; omega]
  · change (g.contsAux 16).a / (g.contsAux 16).b = _
    have cert (n : ℕ) : g.contsAux n = ⟨((continuant n).1:ℝ),((continuant n).2:ℝ)⟩ := by
      induction n using Nat.twoStepInduction with
      | zero => simp [contsAux,continuant]
      | one => simp [contsAux,continuant,gh]
      | more n h₀ h₁ => simp [contsAux,continuant,tail,h₀,h₁,nextConts,nextNum,nextDen]
    have calc16 : continuant 16 = ⟨2143295,221064⟩ := by decide +kernel
    rw [cert,calc16]; norm_num

end GenContFract
