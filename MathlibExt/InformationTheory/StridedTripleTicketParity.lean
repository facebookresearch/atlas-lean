/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Strided parity scans for three marked tickets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan discusses finite uniform sources. The strided three-mark
parity model and its clock ambiguity are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.StridedTripleTicketParity

/-- **Three-mark parity signal at a displaced sample clock.** A uniform sample of
$m+jh$ tickets is taken without replacement from $N$ tickets including three marked
ones. With $D=N-2(m+jh)$, the ordered distinct-triple sign sum is $D^3-(3N-2)D$:
start with the unrestricted cube and remove coincident indices. The positive gain
absorbs the fixed denominator $N(N-1)(N-2)$; $b$ is an offset common to all readings.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan describes a uniform law on a finite support. The clocked
parity readout for three designated tickets is defined here. -/
def reading (N m h g b j : ℝ) :=
  let d := N-2*(m+j*h); b+g*(d^3-(3*N-2)*d)

/-- **Four readings determine the exact dilation freedom of a three-ticket clock.**
Both strides and effective gains are positive. The physical setting has integer
populations at least three and the four sample sizes in range; the equivalence holds
on the real extension as well. Relative to the stride, the centered starting age and
the finite-population correction are identified; the cubic-scale gain and additive
offset must agree. These conditions also suffice at all other clock settings.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan uses finite sources with equal atom masses. The four-setting
calibration and the population-age-stride ambiguity are derived here. -/
theorem classify (N m h g b M a H G B : ℝ) (clock : 0 < h ∧ 0 < H) (gain : 0 < g ∧ 0 < G) :
    let obs := fun j ↦ reading N m h g b j=reading M a H G B j
    let fits := g*h^3=G*H^3 ∧ (N-2*m)/h=(M-2*a)/H ∧ (3*N-2)/h^2=(3*M-2)/H^2 ∧ b=B
    ((∀ j∈[(0:ℝ),1,2,3],obs j) ↔ fits) ∧ (fits ↔ ∀ j,obs j) := by
  intro obs fits; obtain ⟨ph,pH⟩ := clock; obtain ⟨pg,pG⟩ := gain
  let u := (N-2*m)/h; let U := (M-2*a)/H; let c := (3*N-2)/h^2; let C := (3*M-2)/H^2
  let v := g*h^3; let V := G*H^3
  have canon (N m h g b j : ℝ) (nz : h≠0) : reading N m h g b j=
      b+(g*h^3)*(((N-2*m)/h-2*j)^3-(3*N-2)/h^2*((N-2*m)/h-2*j)) := by
    dsimp [reading]; field_simp; ring
  have form j : obs j ↔ b+v*((u-2*j)^3-c*(u-2*j))=B+V*((U-2*j)^3-C*(U-2*j)) := by
    dsimp [obs,u,U,c,C,v,V]; rw [canon _ _ _ _ _ _ ph.ne',canon _ _ _ _ _ _ pH.ne']
  have complete (h : ∀ j∈[(0:ℝ),1,2,3],obs j) : fits := by
    have e := (form _).mp (h 0 (by simp)); have f := (form _).mp (h 1 (by simp))
    have k := (form _).mp (h 2 (by simp)); have l := (form _).mp (h 3 (by simp))
    have w : v=V := by linear_combination -(l-3*k+3*f-e)/48
    rw [←w] at e f k l; have nz : v≠0 := by dsimp [v]; positivity
    have s : u=U := by apply mul_left_cancel₀ nz; linear_combination (k-2*f+e)/24
    rw [←s] at e f k l
    have t : c=C := by apply mul_left_cancel₀ nz; linear_combination (f-e)/2
    rw [←t] at e; exact ⟨w,s,t,by linarith only [e]⟩
  have sound (h : fits) j : obs j := by
    obtain ⟨w,s,t,z⟩ := h; change v=V at w; change u=U at s; change c=C at t
    exact (form j).mpr (by rw [w,s,t,z])
  have short (h : ∀ j,obs j) : ∀ j∈[(0:ℝ),1,2,3],obs j := fun j _ ↦ h j
  exact ⟨⟨complete,fun h ↦ short (sound h)⟩,⟨sound,fun h ↦ complete (short h)⟩⟩

end MathlibExt.InformationTheory.StridedTripleTicketParity
