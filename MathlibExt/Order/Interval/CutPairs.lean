/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.UpperLower.Closure

/-!
# Indexing intervals by pairs of cuts

Represent each cut of a linearly ordered set by its lower side. The interval between cuts with
lower sides `l` and `u` is the set difference `u ∖ l`. A nonempty interval determines both cuts
uniquely; if the interval has to contain `t`, the two cuts can be chosen independently subject to
`t ∉ l` and `t ∈ u`. These equivalences reindex the interval families in the proof of the
decomposition theorem for persistence modules. They need only the linear order, not a topology
or any vector spaces.

## References

* W. Crawley-Boevey, *Decomposition of pointwise finite-dimensional persistence modules*,
  Journal of Algebra and Its Applications 14 (2015), article 1550066,
  [author's version, arXiv:1210.0819v3](https://arxiv.org/pdf/1210.0819v3), §1, p. 1
  (interval convention); §2, p. 2 (cuts); §3, p. 3 (intervals and their cuts); and §7,
  proof of Theorem 1.2, p. 7 (intervals containing a specified index).
-/

@[expose] public section

open Set

namespace Set.OrdConnected

variable {T : Type*} [LinearOrder T]

private abbrev between (l u : LowerSet T) : Set T := (u : Set T) \ l

private lemma between_ordConnected (l u : LowerSet T) : (between l u).OrdConnected :=
  u.lower.ordConnected.inter l.compl.upper.ordConnected

private lemma cuts_lt {I : Set T} (hne : I.Nonempty) : (upperClosure I).compl < lowerClosure I := by
  obtain ⟨a, ha⟩ := hne
  apply lt_of_not_ge
  intro h
  exact (show a ∉ upperClosure I from h (subset_lowerClosure ha)) (subset_upperClosure ha)

private lemma recover_cuts {l u : LowerSet T} {a : T} (ha : a ∈ between l u) :
    ((upperClosure (between l u)).compl, lowerClosure (between l u)) = (l, u) := by
  apply Prod.ext
  · ext x
    change (¬ ∃ z ∈ between l u, z ≤ x) ↔ x ∈ l
    constructor
    · intro h
      by_contra hxl
      by_cases hx : x ∈ u
      · exact h ⟨x, ⟨hx, hxl⟩, le_rfl⟩
      · exact h ⟨a, ha, le_of_not_ge (fun hxa ↦ hx (u.lower hxa ha.1))⟩
    · rintro hx ⟨z, hz, hzx⟩
      exact hz.2 (l.lower hzx hx)
  · ext x
    change (∃ z ∈ between l u, x ≤ z) ↔ x ∈ u
    constructor
    · rintro ⟨z, hz, hxz⟩
      exact u.lower hxz hz.1
    · intro hx
      by_cases hxl : x ∈ l
      · exact ⟨a, ha, le_of_not_ge (fun h ↦ ha.2 (l.lower h hxl))⟩
      · exact ⟨x, ⟨hx, hxl⟩, le_rfl⟩

/-- **Nonempty intervals correspond to strictly nested cuts.** Let $T$ be a linearly ordered
set. Represent a cut by a lower set $L\subseteq T$ and its complement; either side can be empty.
There is a bijection from nonempty intervals $I$ (sets containing every index between any two
of their elements) to pairs of lower sets $L\subsetneq U$. It sends $I$ to

$$
L=\{x\in T:\forall y\in I,\ x<y\},\qquad U=\{x\in T:\exists y\in I,\ x\le y\}.
$$

The inverse sends $(L,U)$ to $U\setminus L$.

Source: W. Crawley-Boevey, [*Decomposition of pointwise finite-dimensional persistence
modules*](https://arxiv.org/pdf/1210.0819v3#page=3), J. Algebra Appl. 14 (2015), §3,
p. 3, the two uniquely determined cuts and their sides. The paper assumes a countable dense
subset in the order topology; the correspondence here uses only the linear order. -/
noncomputable def nonemptyEquivCutPair (T : Type*) [LinearOrder T] :
    {I : Set T // I.Nonempty ∧ I.OrdConnected} ≃ {p : LowerSet T × LowerSet T // p.1 < p.2} where
  toFun I := ⟨((upperClosure I.val).compl, lowerClosure I.val), by exact cuts_lt I.2.1⟩
  invFun p := ⟨(p.val.2 : Set T) \ p.val.1, by
    exact ⟨Set.nonempty_of_not_subset p.2.not_ge, between_ordConnected ..⟩⟩
  left_inv I := by
    apply Subtype.ext
    simpa [sdiff_eq, UpperSet.coe_compl, inter_comm] using I.2.2.upperClosure_inter_lowerClosure
  right_inv p := by
    obtain ⟨a, ha⟩ := Set.nonempty_of_not_subset
      (show ¬ (p.val.2 : Set T) ⊆ p.val.1 from p.2.not_ge)
    exact Subtype.ext (recover_cuts ha)

/-- **Intervals containing a specified index correspond to independent choices of cuts.**
Fix $t$ in a linearly ordered set $T$. The intervals containing $t$, meaning the subsets that
contain $t$ and every index between any two of their elements, are in bijection with the product
of the lower sets $L$ not containing $t$ and the lower sets $U$ containing $t$. Here a lower set
is the lower side of a cut; the upper side is its complement and either side may be empty.
The inverse sends $(L,U)$ to $U\setminus L$. In the forward direction, $L$ consists of the
indices strictly below every member of the interval, and $x$ belongs to $U$ precisely when $x\le y$
for some $y$ in the interval.

Source: W. Crawley-Boevey, [*Decomposition of pointwise finite-dimensional persistence
modules*](https://arxiv.org/pdf/1210.0819v3#page=7), J. Algebra Appl. 14 (2015), §7,
proof of Theorem 1.2, p. 7, using the cut formulas of §3, p. 3. The paper assumes a countable
dense subset in the order topology and descending chain conditions on images and kernels for its
persistence module. The reindexing of intervals here is purely order-theoretic. -/
noncomputable def containingEquivCutPair (t : T) :
    {I : Set T // t ∈ I ∧ I.OrdConnected} ≃
      ({l : LowerSet T // t ∉ l} × {u : LowerSet T // t ∈ u}) where
  toFun I := (⟨(upperClosure I.val).compl, fun h ↦ h (subset_upperClosure I.2.1)⟩,
    ⟨lowerClosure I.val, subset_lowerClosure I.2.1⟩)
  invFun p := ⟨(p.2.val : Set T) \ p.1.val, by exact ⟨⟨p.2.2, p.1.2⟩, between_ordConnected ..⟩⟩
  left_inv I := by
    apply Subtype.ext
    simpa [sdiff_eq, UpperSet.coe_compl, inter_comm] using I.2.2.upperClosure_inter_lowerClosure
  right_inv p := by
    have h := recover_cuts (show t ∈ between p.1.val p.2.val from ⟨p.2.2, p.1.2⟩)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

end Set.OrdConnected
