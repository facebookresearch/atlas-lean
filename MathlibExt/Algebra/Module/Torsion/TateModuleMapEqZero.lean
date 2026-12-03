/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.Torsion.TateModule

/-!
# Additive maps that vanish on Tate modules

For a prime `p` and an additive commutative group `A` with the torsion counts `#A[pⁿ] = (pⁿ)^r`
for every `n`, every point of `A[pⁿ]` is the `n`-th component of a point of the Tate module `T_p A`
(`TateModule.exists_proj_eq_of_natCard_torsionBy_pow_eq`). So, under these torsion counts, an
additive map `f : A → B` induces the zero map `T_p A → T_p B` exactly when it kills the `p`-power
torsion of `A` (`MathlibExt.Algebra.Module.Torsion.TateModule.map_eq_zero_iff`).

Background, not proved here: for an abelian variety `A` of dimension `g` over a field `k`, Milne
(p. 44) recalls that `A_m(k^sep)` has order `m^{2g}` for every `m` prime to the characteristic of
`k`, so that for `p ≠ char k` the counts hold for `A(k^sep)` with `r = 2g`. With these counts, the
theorem here is the step of Milne's proof of his Lemma I.10.6 (p. 45) that turns `T_p α = 0` into
the vanishing of `α` on the `p`-power torsion points (Milne writes `ℓ` for `p`).

## References

* J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008), Chapter I, p. 44 (the order
  `m^{2g}` of `A_m(k^sep)`), Lemma 10.6 and its proof, p. 45,
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>.
-/

@[expose] public section

namespace MathlibExt.Algebra.Module.Torsion.TateModule

variable {p : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A] {r : ℕ}

/-- **Under the torsion counts, an additive map that vanishes on Tate modules kills the `p`-power
torsion.** Let `p` be a prime, `A` and `B` additive commutative groups, and suppose that
`#A[pⁿ] = (pⁿ)^r` for every `n`. For an additive map `f : A → B`, the induced map of Tate modules
`T_p f : T_p A → T_p B` (`MathlibExt.Algebra.Module.Torsion.TateModule.map`) is zero exactly when
`f` vanishes on `A[pⁿ]` for every `n`. The counts are a hypothesis: for abelian varieties they are
background from Milne (see the module documentation), not proved here.

Source: J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008), Lemma 10.6 with its
proof, p. 45, for the step this theorem formalises. -/
theorem map_eq_zero_iff
    (hcard : ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ A ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r)
    {B : Type*} [AddCommGroup B] (f : A →+ B) :
    map (p := p) f = 0 ↔ ∀ n : ℕ, ∀ a ∈ Submodule.torsionBy ℤ A ((p ^ n : ℕ) : ℤ), f a = 0 := by
  constructor
  · intro h n a ha
    obtain ⟨x, hx⟩ := _root_.TateModule.exists_proj_eq_of_natCard_torsionBy_pow_eq hcard n a ha
    rw [_root_.TateModule.proj_apply] at hx
    have hx0 := congrArg (fun y : _root_.TateModule p B => (y : ℕ → B) n) (DFunLike.congr_fun h x)
    simpa [map_apply_coe, hx] using hx0
  · intro h
    refine AddMonoidHom.ext fun x => Subtype.ext (funext fun n => ?_)
    have hx := _root_.TateModule.proj_mem_torsionBy n x
    rw [_root_.TateModule.proj_apply] at hx
    simp [map_apply_coe, h n _ hx]

end MathlibExt.Algebra.Module.Torsion.TateModule
