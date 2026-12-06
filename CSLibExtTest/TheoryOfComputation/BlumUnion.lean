/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.BlumUnion

/-!
# Tests for the McCreight–Meyer union theorem

For every Blum measure, all eventual affine bounds `a * n + b` together form one
computable-bound class. The forward direction absorbs arbitrary slopes and intercepts
into the uniformly computable, pointwise nondecreasing family `(i + 1) * (n + 1)`;
the reverse direction recovers an affine bound from a row of that family.

## References

* McCreight and Meyer, Classes of computable functions defined by bounds on computation,
  Proceedings of the ACM Symposium on Theory of Computing (1969), 79–88.
* Blum, A machine-independent theory of the complexity of recursive functions,
  Journal of the ACM 14 (1967), 322–336.
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExtTest.TheoryOfComputation.BlumUnion

private theorem affine_union (Φ : Cslib.Decidability.BlumMeasure) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ f : ℕ →. ℕ,
      (∃ a b : ℕ, Cslib.Decidability.BlumClass Φ (fun n => a * n + b) f) ↔
        Cslib.Decidability.BlumClass Φ g f := by
  have ht : Computable₂ (fun i n : ℕ => (i + 1) * (n + 1)) :=
    Primrec.nat_mul.to_comp.comp (Computable.succ.comp Computable.fst)
      (Computable.succ.comp Computable.snd)
  have hm : ∀ i n : ℕ, (i + 1) * (n + 1) ≤ (i + 1 + 1) * (n + 1) :=
    fun i n => Nat.mul_le_mul_right (n + 1) (Nat.le_succ (i + 1))
  obtain ⟨g, hg, hclass⟩ := Cslib.BlumUnionWanted.blum_union Φ _ ht hm
  refine ⟨g, hg, fun f => ⟨?_, ?_⟩⟩
  · rintro ⟨a, b, hf⟩
    apply (hclass f).mp
    refine ⟨a + b, Cslib.Decidability.BlumClass.mono (Filter.Eventually.of_forall ?_) hf⟩
    intro n
    calc
      a * n + b ≤ a * (n + 1) + b * (n + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_left a (Nat.le_succ n))
          (by simpa using Nat.mul_le_mul_left b (Nat.succ_le_succ (Nat.zero_le n)))
      _ = (a + b) * (n + 1) := (Nat.add_mul a b (n + 1)).symm
      _ ≤ (a + b + 1) * (n + 1) :=
        Nat.mul_le_mul_right (n + 1) (Nat.le_succ (a + b))
  · intro hf
    obtain ⟨i, hi⟩ := (hclass f).mpr hf
    refine ⟨i + 1, i + 1, ?_⟩
    simpa only [Nat.mul_add, Nat.mul_one] using hi

end CSLibExtTest.TheoryOfComputation.BlumUnion
