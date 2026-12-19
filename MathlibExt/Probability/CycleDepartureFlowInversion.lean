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
# Reconstruction of cycle edge flows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, undirected graph walks, pp. 35–36. Vadhan describes undirected walks and their transition
matrices. The inverse problem from departure masses and its parity alternatives are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CycleDepartureFlowInversion

/-- **Edge flow propagated along a cycle.** Given the total non-holding departure
mass at each successive vertex and an initial incident flow, the next edge carries the
remaining mass. In a reversible walk the two orientations of an edge have equal stationary
mass. Thus the two incident edge flows sum to the vertex's non-holding departure mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, undirected graph walks, pp. 35–36. Vadhan describes undirected transitions and holding
loops. This inverse recurrence uses supplied vertex departure masses. -/
noncomputable def edgeFlow (d : ℕ → ℝ) (t : ℝ) : ℕ → ℝ
  | 0 => t
  | j+1 => d j-edgeFlow d t j

/-- **Parity and nonnegativity classify every cycle-flow reconstruction.** Number
the vertices of a cycle from zero through $n-1$, with $n>0$. The next flow plus the
previous flow must equal the given departure mass at each vertex. All edge values are
forced by the initial value $t$. The zero-start recurrence gives a lower bound on $t$
at each even index and an upper bound at each odd index. For even length, closure is
equivalent to zero final offset and every such $t$ works. For odd length the initial
value must equal half the final offset. These are necessary and sufficient inequalities,
not just tests satisfied by strictly positive flows.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, undirected graph walks, pp. 35–36. Vadhan uses finite undirected walk matrices. The
complete inverse description from departure masses is proved here. -/
theorem inverse (d : ℕ → ℝ) (n : ℕ) (pos : 0 < n) :
    let h := edgeFlow d 0
    let feasible := fun (f : ℕ → ℝ) ↦ f n=f 0 ∧ (∀ j<n,0≤f j) ∧ ∀ j<n,f j+f (j+1)=d j
    let interval := fun t ↦ (∀ j<n,Even j → -h j≤t) ∧ (∀ j<n,Odd j → t≤h j)
    let close := fun t ↦ if Even n then h n=0 else 2*t=h n
    (∀ t j,edgeFlow d t j=h j+(if Even j then t else -t)) ∧
      (∀ t,(∃ f,feasible f ∧ f 0=t) ↔ 0≤t ∧ interval t ∧ close t) ∧
      (∀ f,feasible f → ∀ j≤n,f j=edgeFlow d (f 0) j) ∧
      (Odd n → ∀ f g,feasible f → feasible g → ∀ j≤n,f j=g j) := by
  intro h feasible interval close
  have form t j : edgeFlow d t j=h j+(if Even j then t else -t) := by
    induction j with
    | zero => simp [h,edgeFlow]
    | succ j ih => change d j-edgeFlow d t j=d j-h j+_; rw [ih]; simp only [Nat.even_add_one]
                   by_cases e : Even j <;> simp [e] <;> ring
  have force f (ok : feasible f) j (le : j≤n) : f j=edgeFlow d (f 0) j := by
    induction j with
    | zero => rfl
    | succ j ih => have sum := ok.2.2 j (by omega)
                   rw [edgeFlow,← ih (by omega)]; linarith
  have iff t : (∃ f,feasible f ∧ f 0=t) ↔ 0≤t ∧ interval t ∧ close t := by
    have bound : (∀ j<n,0≤edgeFlow d t j) ↔ interval t := by
      constructor
      · intro nn; constructor
        · intro j hj even; have x := nn j hj; rw [form,ite_eq_left even] at x; linarith
        · intro j hj odd; have x := nn j hj
          rw [form,ite_eq_right (Nat.not_even_iff_odd.mpr odd)] at x; linarith
      · intro b j hj; rw [form]; split_ifs with e
        · linarith [b.1 j hj e]
        · linarith [b.2 j hj (Nat.not_even_iff_odd.mp e)]
    have wrap : edgeFlow d t n=t ↔ close t := by
      rw [form]; dsimp only [close]; by_cases e : Even n
      · simp [e]
      · simp only [e,ite_false]; constructor <;> intro z <;> linarith
    constructor
    · rintro ⟨f,ff,rfl⟩; refine ⟨ff.2.1 0 pos,bound.mp (fun j hj ↦ ?_),wrap.mp ?_⟩
      · rw [← force f ff j hj.le]; exact ff.2.1 j hj
      · rw [← force f ff n le_rfl]; exact ff.1
    · rintro ⟨_,bd,cl⟩; refine ⟨edgeFlow d t,⟨wrap.mpr cl,bound.mpr bd,?_⟩,rfl⟩
      intro j _; change edgeFlow d t j+(d j-edgeFlow d t j)=d j; ring
  refine ⟨form,iff,force,?_⟩; intro odd f g hf hg j hj
  have a := ((iff (f 0)).mp ⟨f,hf,rfl⟩).2.2; have b := ((iff (g 0)).mp ⟨g,hg,rfl⟩).2.2
  dsimp [close] at a b; rw [ite_eq_right (Nat.not_even_iff_odd.mpr odd)] at a b
  rw [force f hf j hj,force g hg j hj,show f 0=g 0 by linarith]

end MathlibExt.Probability.CycleDepartureFlowInversion
