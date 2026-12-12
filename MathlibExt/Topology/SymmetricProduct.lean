/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Sym.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic

/-!
# The quotient topology on finite symmetric products

Use Mathlib's `Sym X n` (multisets of cardinality `n`) for unordered tuples. Opening the
`Topology.SymmetricProduct` scope equips it with the quotient topology from the product `Fin n → X`.

## References

* A. Hatcher, *Algebraic Topology*, author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §4.K, “Symmetric Products”, printed p. 481.
-/

noncomputable section

namespace Topology.SymmetricProduct

/-- **The unordered tuple in a finite symmetric product.**
The finite symmetric product forgets the order of an $n$-tuple of points, retaining every
point with its multiplicity. At $n=0$ the result is the empty multiset.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=490),
author's online edition, §4.K, “Symmetric Products”, p. 481. -/
@[expose] public def unordered {X : Type*} {n : ℕ} (a : Fin n → X) : Sym X n :=
  ⟨Finset.univ.val.map a, by simp⟩

public scoped instance instPermutationQuotientTopology {X : Type*} [TopologicalSpace X] {n : ℕ} :
    TopologicalSpace (Sym X n) :=
  TopologicalSpace.coinduced unordered inferInstance

/-- **Finite symmetric products have the quotient topology.**
For any space $X$ and $n\ge0$, the map $X^n\to\operatorname{SP}^n(X)$ forgetting the order
is a surjective quotient map. Thus continuity out of this space can be checked on ordered tuples.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=490),
author's online edition, §4.K, “Symmetric Products”, p. 481, for the permutation quotient. -/
public theorem isQuotientMap_unordered {X : Type*} [TopologicalSpace X] (n : ℕ) :
    IsQuotientMap (unordered (X := X) (n := n)) := by
  refine ⟨⟨rfl⟩, ?_⟩
  rintro ⟨s, hs⟩
  induction s using Quotient.inductionOn with | _ l =>
    change l.length = n at hs; subst n
    exact ⟨l.get, Subtype.ext (by simp [unordered])⟩

public scoped instance instCompactPermutationQuotient {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (n : ℕ) :
    CompactSpace (Sym X n) :=
  Function.Surjective.compactSpace (isQuotientMap_unordered n).continuous
    (isQuotientMap_unordered n).surjective

/-- **Continuous maps act on finite symmetric products.**
A continuous map $X\to Y$ induces a continuous map on unordered $n$-tuples by applying the
map to each entry; multiplicities add when images coincide.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=490),
author's online edition, §4.K, “Symmetric Products”, p. 481, on the induced map. -/
public theorem continuous_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) (n : ℕ) : Continuous (Sym.map (n := n) f) := by
  apply (isQuotientMap_unordered n).continuous_iff.mpr
  have h (v : Fin n → X) : Sym.map f (unordered v) = unordered (f ∘ v) :=
    Sym.ext (Multiset.map_map f v Finset.univ.val)
  change Continuous (fun v : Fin n → X ↦ Sym.map f (unordered v))
  simp_rw [h]
  exact (isQuotientMap_unordered n).continuous.comp (continuous_pi fun i ↦
    hf.comp (continuous_apply i))

/-- **Homeomorphisms induce homeomorphisms of finite symmetric products.**
A homeomorphism $X\cong Y$ identifies their $n$-fold symmetric products by acting on the
entries of a multiset. The inverse acts by the inverse homeomorphism.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=490),
author's online edition, §4.K, “Symmetric Products”, p. 481. This homeomorphism is the
invertible case of the induced maps described there. -/
@[expose] public def homeomorphCongr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (n : ℕ) : Sym X n ≃ₜ Sym Y n where
  toEquiv := Sym.equivCongr e.toEquiv
  continuous_toFun := continuous_map e.continuous n
  continuous_invFun := continuous_map e.symm.continuous n

/-- **Padding an unordered tuple by a basepoint.**
Adding a fixed point of a space gives a continuous map from the $n$-fold symmetric product
to the $(n+1)$-fold symmetric product. The new tuple includes the basepoint once more, even
if it already occurred.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=490),
author's online edition, §4.K, “Symmetric Products”, p. 481, for the maps in the direct system. -/
@[expose] public def addPoint {X : Type*} [TopologicalSpace X] (x : X) (n : ℕ) :
    C(Sym X n, Sym X (n + 1)) where
  toFun := Sym.cons x
  continuous_toFun := (isQuotientMap_unordered n).continuous_iff.mpr (by
    have h (v : Fin n → X) : Sym.cons x (unordered v) = unordered (Fin.cons x v) := by
      apply Sym.ext
      change x ::ₘ Finset.univ.val.map v = Finset.univ.val.map (Fin.cons x v)
      simp [List.ofFn_succ]
    change Continuous (fun v : Fin n → X ↦ Sym.cons x (unordered v))
    simp_rw [h]; apply (isQuotientMap_unordered (n + 1)).continuous.comp
    apply continuous_pi; intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using (continuous_const (y := x))
    | succ j =>
      simpa only [Fin.cons_succ] using (continuous_apply j : Continuous (fun v : Fin n → X ↦ v j)))

end Topology.SymmetricProduct

end
