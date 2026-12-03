/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.Loop
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Multilinear matroids

A matroid multilinear over a field is one represented, for some integer `c ≥ 1`, by
subspaces whose spanned dimensions are `c` times its ranks (`c = 1` gives linear
representations). A `c`-arrangement is a family of subspaces each of dimension exactly `c`
such that every sum of them has dimension a multiple of `c`. For a matroid without loops
the two notions agree; a matroid with a loop can be multilinear but is never representable
as a `c`-arrangement with `c ≥ 1`.

## References

* L. Kühne and G. Yashfe, *On entropic and almost multilinear representability of
  matroids*, Duke Math. J. 175 (2026), no. 8, 1363–1451 (arXiv:2206.03465v3),
  Definition 2.2.
* L. Kühne and G. Yashfe, *Representability of matroids by `c`-arrangements is
  undecidable*, Israel J. Math. 252 (2022), no. 1, 95–147 (arXiv:1912.06123v2),
  Definitions 1.1 and 3.1.
-/

universe u uF

namespace MathlibExt.Combinatorics.MultilinearMatroidWanted

/-- **Multilinear matroid over a field** (Kühne and Yashfe, *On entropic and almost
multilinear representability of matroids*, Definition 2.2 of arXiv:2206.03465v3). A finite
matroid `M` with ground set `E` and rank function `r` is multilinear over `F` if there are
an integer `c ≥ 1`, a vector space `V` over `F` and subspaces `W e ⊆ V` for `e ∈ E` such
that `r(S) = (1/c) dim (∑_{e ∈ S} W e)` for all `S ⊆ E`, stated multiplicatively as
`c * r(S) = dim (∑_{e ∈ S} W e)` to avoid division. The span of the ground-set subspaces
is required to be finite-dimensional so that `finrank` agrees with the source's
dimensions. -/
public def IsMultilinearOver {α : Type u} (M : Matroid α) [M.Finite] (F : Type uF)
    [Field F] : Prop :=
  ∃ (c : ℕ) (_ : 1 ≤ c) (V : Type (max u uF)) (_ : AddCommGroup V) (_ : Module F V)
    (W : α → Submodule F V),
    FiniteDimensional F (⨆ e ∈ M.E, W e : Submodule F V) ∧
      ∀ S : Set α, S ⊆ M.E →
        c * (M.eRk S).toNat = Module.finrank F (⨆ e ∈ S, W e : Submodule F V)

/-- **Multilinear matroid** (Kühne and Yashfe, *On entropic and almost multilinear
representability of matroids*, Definition 2.2 of arXiv:2206.03465v3). A finite matroid is
multilinear if it is multilinear over some field. -/
public def IsMultilinear {α : Type*} (M : Matroid α) [M.Finite] : Prop :=
  ∃ (F : Type*) (_ : Field F), IsMultilinearOver M F

/-- **`c`-arrangement** (Kühne and Yashfe, *Representability of matroids by
`c`-arrangements is undecidable*, Definition 1.1 of arXiv:1912.06123v2). A family of
subspaces is a `c`-arrangement, for `c ≥ 1`, if each of them has dimension exactly `c` and
every sum of them is finite-dimensional of dimension a multiple of `c`. -/
public def IsCArrangement {ι F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (W : ι → Submodule F V) (c : ℕ) : Prop :=
  1 ≤ c ∧
    (∀ i, Module.finrank F (W i) = c) ∧
      ∀ S : Set ι,
        FiniteDimensional F (⨆ i ∈ S, W i : Submodule F V) ∧
          c ∣ Module.finrank F (⨆ i ∈ S, W i : Submodule F V)

/-- **Matroid representable as a `c`-arrangement** (Kühne and Yashfe, *Representability of
matroids by `c`-arrangements is undecidable*, Definition 3.1 of arXiv:1912.06123v2). A
finite matroid `M` with ground set `E` is representable as a `c`-arrangement over `F` if
some `c`-arrangement family (hence `c ≥ 1`) indexed by `E` satisfies the multilinear
identity `c * r(S) = dim (∑_{e ∈ S} W e)` for all `S ⊆ E`, with finite-dimensional span. -/
public def IsRepresentableAsCArrangement {α : Type u} (M : Matroid α) [M.Finite]
    (F : Type uF) [Field F] (c : ℕ) : Prop :=
  ∃ (V : Type (max u uF)) (_ : AddCommGroup V) (_ : Module F V)
    (W : α → Submodule F V),
    IsCArrangement (fun x : {x // x ∈ M.E} => W x.val) c ∧
      FiniteDimensional F (⨆ e ∈ M.E, W e : Submodule F V) ∧
        ∀ S : Set α, S ⊆ M.E →
          c * (M.eRk S).toNat = Module.finrank F (⨆ e ∈ S, W e : Submodule F V)

/-- **Multilinearity against `c`-arrangement representability** (Kühne and Yashfe,
*Representability of matroids by `c`-arrangements is undecidable*, arXiv:1912.06123v2,
Definitions 1.1 and 3.1). A finite matroid is representable as a `c`-arrangement over `F`
for some `c` if and only if it is multilinear over `F` and loopless: without loops,
`r({e}) = 1` forces `dim W e = c`, while a matroid with a loop is never representable as
a `c`-arrangement (a loop would need `dim W e = 0 ≠ c`) though it can still be multilinear
(with `W e = 0`). -/
public theorem_wanted isMultilinearOver_iff_representableAsCArrangement {α F : Type*}
    [Field F] (M : Matroid α) [M.Finite] :
    (IsMultilinearOver M F ∧ M.Loopless) ↔
      ∃ c : ℕ, IsRepresentableAsCArrangement M F c

end MathlibExt.Combinatorics.MultilinearMatroidWanted
