/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

private abbrev Grid (n : ℕ) := Fin (n + 1)
/-- **Corner colorings and the exactly-sum problem.** Use inputs in $\{0,\ldots,n\}$.
A grid coloring with no nontrivial monochromatic corner gives a protocol announcing one color
and two verification bits. Conversely, any cover of the sum-$n$ plane by $c$ accepting cylinder
intersections induces a corner-free $c$-coloring of the square $\{0,\ldots,\lfloor n/3\rfloor\}^2$.
Here corners may have positive or negative nonzero step. A color from $c$ choices can be sent
in $\lceil\log_2 c\rceil$ bits.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644).
N. Linial and A. Shraibman,
[*Larger Corner-Free Sets from Better NOF Exactly-N
Protocols*](https://arxiv.org/abs/2102.00421v1),
§1, Claim 1.2(2), p. 3, says that the first-message classes of a one-round protocol are
corner-free. The two implications with the stated grid sizes and verification bits are proved
here. -/
theorem exactly_sum_corner_bounds (n c : ℕ) :
    let G := Fin (n + 1)
    let small := Fin (n / 3 + 1)
    ((∃ q : G → G → Fin c, ∀ x y u v, u.val + y.val = x.val + v.val →
      q x y = q u y → q x y = q x v → u = x) →
      ∃ (msg : G → G → Fin c) (a b : Fin c → G → G → Bool), ∀ x y z,
        (x.val + y.val + z.val = n ↔ a (msg x y) y z = true ∧ b (msg x y) x z = true)) ∧
    (∀ A B D : Fin c → G → G → Prop,
      (∀ x y z, x.val + y.val + z.val = n ↔ ∃ t, A t y z ∧ B t x z ∧ D t x y) →
      ∃ q : small → small → Fin c, ∀ x y u v, u.val + y.val = x.val + v.val →
        q x y = q u y → q x y = q x v → u = x) := by
  classical
  dsimp only
  constructor
  · rintro ⟨q,free⟩
    refine ⟨q, fun t y z => decide (∃ u, u.val + y.val + z.val = n ∧ q u y = t),
      fun t x z => decide (∃ v, x.val + v.val + z.val = n ∧ q x v = t), fun x y z => ?_⟩
    simp only [decide_eq_true_eq]
    constructor
    · exact fun h => ⟨⟨x,h,rfl⟩, ⟨y,h,rfl⟩⟩
    · rintro ⟨⟨u,hu,hc⟩,v,hv,hd⟩
      have e := free x y u v (by omega) hc.symm hd.symm
      simpa [e] using hu
  · intro A B D cover
    let emb (i : Grid (n/3)) : Grid n := ⟨i.val, by have := i.isLt; omega⟩
    let z (i j : Grid (n/3)) : Grid n := ⟨n-i.val-j.val, by omega⟩
    have plane (i j) : (emb i).val + (emb j).val + (z i j).val = n := by
      have := i.isLt; have := j.isLt; dsimp [emb,z]; omega
    choose q hq using fun i j => (cover (emb i) (emb j) (z i j)).mp (plane i j)
    refine ⟨q, fun x y u v sum hx hy => ?_⟩
    have zz : z x v = z u y := Fin.ext (by dsimp [z]; omega)
    have h := (cover (emb x) (emb y) (z u y)).mpr ⟨q x y,
      hx ▸ (hq u y).1, by rw [hy, ← zz]; exact (hq x v).2.1, (hq x y).2.2⟩
    have h' := plane u y
    apply Fin.ext; dsimp [emb] at h h'; omega

end MathlibExt.Computability.CommunicationComplexity
