/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.HomotopyGroupTrivial

/-!
# The cubical loop-space degree shift

The first cube coordinate is the loop parameter; concatenation in an old cube coordinate is
concatenation in the corresponding successor coordinate of the larger cube.

## References

* J. P. May, *A Concise Course in Algebraic Topology*, University of Chicago Press, 1999,
  author's revised online edition, Chapter 8, §2, pp. 57–58; Chapter 9, §1, p. 65; and
  Chapter 11, §2, p. 85.
-/

@[expose] public section

open ContinuousMap Topology GenLoop
open scoped unitInterval Topology.Homotopy

namespace HomotopyGroup

variable {X : Type*} [TopologicalSpace X] {x : X} {n : ℕ}

private theorem cons_side (v : I^(Fin n)) (t : I) (hv : v ∈ Cube.boundary _) :
    Fin.cons t v ∈ Cube.boundary _ := by
  obtain ⟨i, hi⟩ := hv; exact ⟨i.succ, by simpa using hi⟩

private def slicedLoop (p : Ω^ (Fin (n + 1)) X x) (v : I^(Fin n)) : Path x x where
  toFun t := p (Fin.cons t v)
  continuous_toFun := p.val.continuous.comp
    (continuous_id.finCons (A := fun _ : Fin (n + 1) ↦ I) continuous_const)
  source' := GenLoop.boundary p _ ⟨0, Or.inl (Fin.cons_zero ..)⟩
  target' := GenLoop.boundary p _ ⟨0, Or.inr (Fin.cons_zero ..)⟩

private def sliceCube (p : Ω^ (Fin (n + 1)) X x) : Ω^ (Fin n) (Path x x) (Path.refl x) :=
  ⟨⟨slicedLoop p, Path.continuous_uncurry_iff.mp
    (p.val.continuous.comp (continuous_snd.finCons (A := fun _ : Fin (n + 1) ↦ I) continuous_fst))⟩,
    fun v hv ↦ Path.ext (funext fun t ↦ GenLoop.boundary p _ (cons_side v t hv))⟩

-- Evaluate the cube of loops using the first coordinate as loop time.
def evalLoopCube (p : Ω^ (Fin n) (Path x x) (Path.refl x)) : Ω^ (Fin (n + 1)) X x := by
  let g (v : I^(Fin (n + 1))) := p (v ∘ Fin.succ) (v 0)
  have hg : Continuous g := by
    dsimp [g]; exact continuous_eval.comp ((p.val.continuous.comp
      (continuous_pi fun i ↦ continuous_apply i.succ)).prodMk (continuous_apply 0))
  refine ⟨⟨g, hg⟩, fun v ⟨i, hi⟩ ↦ ?_⟩
  cases i using Fin.cases with
  | zero => rcases hi with h | h <;> simp [g, h]
  | succ j => change p (v ∘ Fin.succ) (v 0) = x; rw [GenLoop.boundary p _ ⟨j, hi⟩]; rfl

@[simp] theorem evalLoopCube_apply (p : Ω^ (Fin n) (Path x x) (Path.refl x)) (v : I^(Fin (n + 1))) :
    evalLoopCube p v = p (v ∘ Fin.succ) (v 0) := rfl

private theorem join_congr {p q : Ω^ (Fin n) (Path x x) (Path.refl x)}
    (h : GenLoop.Homotopic p q) : GenLoop.Homotopic (evalLoopCube p) (evalLoopCube q) := by
  obtain ⟨H⟩ := h
  refine ⟨{ toFun uv := H (uv.1, uv.2 ∘ Fin.succ) (uv.2 0)
            continuous_toFun := ?_
            map_zero_left := fun _ ↦ by simp [evalLoopCube]
            map_one_left := fun _ ↦ by simp [evalLoopCube]
            prop' := ?_ }⟩
  · exact continuous_eval.comp ((H.continuous.comp (continuous_fst.prodMk
      (continuous_pi fun i ↦ (continuous_apply i.succ).comp continuous_snd))).prodMk
        ((continuous_apply 0).comp continuous_snd))
  · intro u v hv; obtain ⟨i, hi⟩ := hv
    change H (u, v ∘ Fin.succ) (v 0) = p (v ∘ Fin.succ) (v 0)
    cases i using Fin.cases with
    | zero => rcases hi with h | h <;> simp [h]
    | succ j => exact congrArg (fun l : Path x x ↦ l (v 0)) (H.eq_fst u ⟨j, hi⟩)

private theorem slice_congr {p q : Ω^ (Fin (n + 1)) X x} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (sliceCube p) (sliceCube q) := by
  obtain ⟨H⟩ := h
  let loop (uv : I × I^(Fin n)) : Path x x :=
    { toFun t := H (uv.1, Fin.cons t uv.2)
      continuous_toFun := H.continuous.comp (continuous_const.prodMk
        (continuous_id.finCons (A := fun _ : Fin (n + 1) ↦ I) continuous_const))
      source' := (H.eq_fst _ ⟨0, Or.inl (Fin.cons_zero ..)⟩).trans
        (GenLoop.boundary p _ ⟨0, Or.inl (Fin.cons_zero ..)⟩)
      target' := (H.eq_fst _ ⟨0, Or.inr (Fin.cons_zero ..)⟩).trans
        (GenLoop.boundary p _ ⟨0, Or.inr (Fin.cons_zero ..)⟩) }
  refine ⟨{ toFun := loop
            continuous_toFun := Path.continuous_uncurry_iff.mp ?_
            map_zero_left v := Path.ext (funext fun t ↦ H.apply_zero _)
            map_one_left v := Path.ext (funext fun t ↦ H.apply_one _)
            prop' u v hv := Path.ext (funext fun t ↦ H.eq_fst u (cons_side v t hv)) }⟩
  exact H.continuous.comp (continuous_fst.fst.prodMk
    (continuous_snd.finCons (A := fun _ : Fin (n + 1) ↦ I) continuous_fst.snd))

/-- **Loop-space degree shift.** For a pointed space $(X,x)$ and $q\ge0$, cubical classes in
$\pi_q(\Omega X,c_x)$ correspond bijectively to classes in $\pi_{q+1}(X,x)$. On a cube of
loops $p$, the larger cube evaluates $p(v)$ at its first coordinate $t$. For $q=0$, the source
is the set of path components of the based loop space, not a positive-degree homotopy group.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 8, §2, pp. 57–58, for loop-suspension adjunction in compactly generated spaces;
Chapter 9, §1, p. 65, for the degree shift $\pi_n(X)=\pi_{n-1}(\Omega X)$, stated there for based
compactly generated spaces. -/
@[no_expose] noncomputable def loopDegreeEquiv (n : ℕ) (x : X) :
    π_ n (Path x x) (Path.refl x) ≃ π_ (n + 1) X x where
  toFun := Quotient.map evalLoopCube fun _ _ ↦ join_congr
  invFun := Quotient.map sliceCube fun _ _ ↦ slice_congr
  left_inv := Quotient.ind fun p ↦ congrArg Quotient.mk' (GenLoop.ext _ _ fun v ↦
    Path.ext (funext fun t ↦ by
      change p (Fin.cons t v ∘ Fin.succ) (Fin.cons (α := fun _ : Fin (n + 1) ↦ I) t v 0) = p v t
      simp))
  right_inv := Quotient.ind fun p ↦ congrArg Quotient.mk' (GenLoop.ext _ _ fun v ↦
    congrArg p (Fin.cons_self_tail v))

@[simp] theorem loopDegreeEquiv_mk (p : Ω^ (Fin n) (Path x x) (Path.refl x)) :
    loopDegreeEquiv n x ⟦p⟧ = ⟦evalLoopCube p⟧ := Quotient.sound (GenLoop.Homotopic.refl _)

private theorem join_trans (i : Fin n) (p q : Ω^ (Fin n) (Path x x) (Path.refl x)) :
    evalLoopCube (transAt i p q) = transAt i.succ (evalLoopCube p) (evalLoopCube q) := by
  ext v
  simp only [evalLoopCube_apply, transAt, GenLoop.coe_copy, Function.comp_apply]
  split_ifs <;> simp [Function.update_comp_eq_of_injective _ (Fin.succ_injective _),
    Function.update_of_ne (Fin.succ_ne_zero _).symm]

/-- **Loop-space degree shift as a group isomorphism.** In every positive degree $q$, evaluating
an $q$-cube of based loops in the loop parameter induces a group isomorphism
$\pi_q(\Omega X,c_x)\cong\pi_{q+1}(X,x)$.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 8, §2, pp. 57–58, for the adjunction and concatenation in compactly generated spaces;
Chapter 9, §1, p. 65, for the degree shift $\pi_n(X)=\pi_{n-1}(\Omega X)$, stated there for based
compactly generated spaces. -/
noncomputable def loopDegreeMulEquiv (n : ℕ) (x : X) :
    π_ (n + 1) (Path x x) (Path.refl x) ≃* π_ (n + 2) X x where
  toEquiv := loopDegreeEquiv (n + 1) x
  map_mul' a b := by
    induction a using Quotient.inductionOn with | h p => ?_
    induction b using Quotient.inductionOn with | h q => ?_
    have h₁ := mul_spec (i := (0 : Fin (n + 1))) (p := p) (q := q)
    have h₂ := mul_spec (i := (0 : Fin (n + 1)).succ) (p := evalLoopCube p) (q := evalLoopCube q)
    exact (congrArg (loopDegreeEquiv (n + 1) x) h₁).trans
      ((congrArg Quotient.mk' (join_trans 0 q p)).trans h₂.symm)

end HomotopyGroup
