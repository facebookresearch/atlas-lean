/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

/-!
# Triangle contributions to the third centered cut moment

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. Vadhan chooses a uniform vertex subset for
a cut. The third centered moment and its structural zero case are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.RandomCutTriangleSkew
open BooleanCube Finset
variable {n : ℕ}

/-- **Cut score in edge characters.** For each two-element edge the character
is minus one when its endpoints lie on opposite sides and plus one otherwise. The
factor of one half therefore counts exactly the weights of crossing edges.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. Vadhan uses a uniformly random vertex
subset as a cut. Weighted two-element edges are used here. -/
noncomputable def cut (E : Finset (Finset (Fin n))) (w : Finset (Fin n) → ℝ) (S : BoolCube n) :=
  ∑ e ∈ E,w e*(1-cubeChi n e S)/2

/-- **Third centered cut moment and triangles.** On a finite loopless graph take
one fair independent side bit at each vertex. Eight times the negative third centered
moment of the weighted cut equals the sum of products over ordered triangle triples.
For two-element edges, the third edge of a triangle is the symmetric difference of
the first two. If every listed weight is positive, zero skew is equivalent to the
absence of any such triangle. The moment formula also allows signed weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. Vadhan calculates the mean size of a
uniform cut. The cubic identity and triangle-free criterion are proved here. -/
theorem skew (E : Finset (Finset (Fin n))) (w : Finset (Fin n) → ℝ) (pair : ∀ e ∈ E, e.card = 2) :
    let avg := fun (f : BoolCube n → ℝ) ↦ (∑ x,f x)/(2:ℝ)^n
    let m := (∑ e ∈ E,w e)/2
    let tri := fun e f : Finset (Fin n) ↦ (e \ f) ∪ (f \ e)
    let W := ∑ e ∈ E,∑ f ∈ E,∑ g ∈ E,if tri e f=g then w e*w f*w g else 0
    avg (cut E w)=m ∧ (-8)*avg (fun S ↦ (cut E w S-m)^3)=W ∧
      ((∀ e ∈ E,0<w e) → (W=0 ↔ ∀ e ∈ E,∀ f ∈ E,tri e f ∉ E)) := by
  classical
  intro avg m tri W
  have nz : (2:ℝ)^n≠0 := by positivity
  have mul (a : ℝ) (f : BoolCube n → ℝ) : avg (fun S ↦ a*f S)=a*avg f := by
    dsimp [avg]; rw [← mul_sum]; ring
  have add (F : Finset (Fin n) → BoolCube n → ℝ) :
      avg (fun S ↦ ∑ e ∈ E,F e S)=∑ e ∈ E,avg (F e) := by
    dsimp only [avg]; rw [sum_comm,sum_div]
  have chi (e : Finset (Fin n)) : avg (cubeChi n e)=if e=∅ then 1 else 0 := by
    dsimp only [avg]; rw [sum_cubeChi_eq_ite]; split_ifs <;> simp [nz]
  have repr (T : Finset (Fin n)) (x : BoolCube n) :
      cubeChi n T x=∏ i,if i ∈ T then cubeVal (x i) else 1 := by
    simp [cubeChi,Finset.prod_ite_mem]
  have mult (e f : Finset (Fin n)) (x : BoolCube n) :
      cubeChi n e x*cubeChi n f x=cubeChi n (tri e f) x := by
    rw [repr,repr,← prod_mul_distrib,repr]; apply prod_congr rfl; intro i _
    by_cases a : i ∈ e <;> by_cases b : i ∈ f <;> cases x i <;> simp [a,b,tri,cubeVal]
  have tr e f g : avg (fun S ↦ (cubeChi n e S*cubeChi n f S)*cubeChi n g S)=
      if tri e f=g then 1 else 0 := by
    simp_rw [mult e f]; dsimp only [avg]; rw [sum_cubeChi_mul_cubeChi_eq_ite]
    split_ifs <;> simp [nz]
  let A := fun e S ↦ w e*cubeChi n e S
  have centered S : cut E w S-m=(-1/2)*(∑ e ∈ E,A e S) := by
    dsimp only [cut,m,A]; rw [sum_div,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl; intro e _; ring
  have mean0 : avg (fun S ↦ cut E w S-m)=0 := by
    simp_rw [centered]; rw [mul,add]; apply mul_eq_zero_of_right; apply sum_eq_zero; intro e he
    have ne : e≠∅ := by intro z; have := pair e he; simp [z] at this
    dsimp only [A]; rw [mul,chi,ite_eq_right ne,mul_zero]
  have const : avg (fun _ ↦ m)=m := by dsimp [avg]; simp [nz]
  have mean : avg (cut E w)=m := by
    change (∑ S : BoolCube n,(cut E w S-m))/_=0 at mean0
    rw [sum_sub_distrib,sub_div] at mean0; change _-avg (fun _ ↦ m)=0 at mean0
    rw [const] at mean0; linarith
  let term := fun e f g S ↦ (w e*w f*w g)*((cubeChi n e S*cubeChi n f S)*cubeChi n g S)
  have expand S : (-8)*(cut E w S-m)^3=∑ e ∈ E,∑ f ∈ E,∑ g ∈ E,term e f g S := by
    have prod e f g : term e f g S=A e S*(A f S*A g S) := by dsimp [term,A]; ring
    simp_rw [prod,← mul_sum,← sum_mul]; rw [centered]; ring
  have wg e f g : avg (term e f g)=if tri e f=g then w e*w f*w g else 0 := by
    dsimp only [term]; rw [mul,tr]; split_ifs <;> ring
  refine ⟨mean,?_,?_⟩
  · rw [← mul]; simp_rw [expand,add,wg]; rfl
  · intro pos; let term' := fun e f g ↦ if tri e f=g then w e*w f*w g else 0
    have nn e (he : e ∈ E) f (hf : f ∈ E) g (hg : g ∈ E) : 0≤term' e f g := by
      dsimp [term']; split_ifs <;> positivity [pos e he,pos f hf,pos g hg]
    constructor
    · intro z e he f hf hg
      have l := (sum_eq_zero_iff_of_nonneg (fun e he ↦
        sum_nonneg (fun f hf ↦ sum_nonneg (fun g hg ↦ nn e he f hf g hg)))).mp z e he
      have r := (sum_eq_zero_iff_of_nonneg (fun f hf ↦
        sum_nonneg (fun g hg ↦ nn e he f hf g hg))).mp l f hf
      have q := (sum_eq_zero_iff_of_nonneg (fun g hg ↦ nn e he f hf g hg)).mp r _ hg
      simp only [term',ite_eq_left rfl] at q
      exact (mul_pos (mul_pos (pos e he) (pos f hf)) (pos _ hg)).ne' q
    · intro h; apply sum_eq_zero; intro e he; apply sum_eq_zero; intro f hf
      apply sum_eq_zero; intro g hg
      change (if tri e f=g then w e*w f*w g else 0)=0
      exact ite_eq_right (fun (eq : tri e f=g) ↦ h e he f hf (eq ▸ hg))

end MathlibExt.Combinatorics.RandomCutTriangleSkew
