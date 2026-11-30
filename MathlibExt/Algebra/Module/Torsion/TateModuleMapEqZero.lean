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

For an additive commutative group `A` with the torsion counts `#A[pⁿ] = (pⁿ)^r` for every `n`,
every point of `A[pⁿ]` is the `n`-th component of a point of the Tate module `T_p A`
(`MathlibExt.Algebra.Module.Torsion.TateModule.exists_coe_eq_of_natCard_torsionBy_pow_eq`). So an
additive map `f : A → B` induces the zero map `T_p A → T_p B` exactly when it kills the `p`-power
torsion of `A` (`MathlibExt.Algebra.Module.Torsion.TateModule.map_eq_zero_iff`).

For the group `A(k^sep)` of an abelian variety of dimension `g` over a field `k` and `p ≠ char k`,
the counts hold with `r = 2g`; this is the step of Milne's proof of his Lemma I.10.6 that turns
`T_ℓ α = 0` into the vanishing of `α` on the `ℓ`-power torsion points.

## References

* J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008), Chapter I, p. 44 (the order
  `m^{2g}` of `A_m(k^sep)`), Lemma 10.6 and its proof, p. 45,
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>.
-/

@[expose] public section

namespace MathlibExt.Algebra.Module.Torsion.TateModule

variable {p : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A] {r : ℕ}

-- Under the torsion counts `#A[pⁿ] = (pⁿ)^r`, every point of `A[pⁿ]` is the `n`-th component of a
-- point of the Tate module: lift it step by step through multiplication by `p`.
theorem exists_coe_eq_of_natCard_torsionBy_pow_eq
    (hcard : ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ A ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r)
    {n : ℕ} {a : A} (ha : a ∈ Submodule.torsionBy ℤ A ((p ^ n : ℕ) : ℤ)) :
    ∃ x : _root_.TateModule p A, (x : ℕ → A) n = a := by
  classical
  have hlift : ∀ (k : ℕ) (m : Submodule.torsionBy ℤ A ((p ^ k : ℕ) : ℤ)),
      ∃ m' : Submodule.torsionBy ℤ A ((p ^ (k + 1) : ℕ) : ℤ), (p : ℤ) • (m' : A) = m := by
    intro k m
    obtain ⟨m', hm', h⟩ := _root_.TateModule.exists_smul_eq_of_mem_torsionBy hcard m.2
    exact ⟨⟨m', hm'⟩, h⟩
  choose next hnext using hlift
  refine ⟨⟨_root_.TateModule.liftFun next n ⟨a, ha⟩,
    _root_.TateModule.liftFun_mem hnext n ⟨a, ha⟩⟩, ?_⟩
  change _root_.TateModule.liftFun next n ⟨a, ha⟩ n = a
  rw [_root_.TateModule.liftFun_of_le le_rfl,
    _root_.TateModule.coe_liftAux_congr (Nat.sub_self n)]
  rfl

/-- **An additive map that vanishes on Tate modules kills the `p`-power torsion.** Let `p` be a
prime, `A` and `B` additive commutative groups, and suppose that `#A[pⁿ] = (pⁿ)^r` for every `n`.
For an additive map `f : A → B`, the induced map of Tate modules `T_p f : T_p A → T_p B`
(`MathlibExt.Algebra.Module.Torsion.TateModule.map`) is zero exactly when `f` vanishes on `A[pⁿ]`
for every `n`.

For the group `A(k^sep)` of an abelian variety of dimension `g` over a field `k` and `p` different
from the characteristic of `k`, the counts hold with `r = 2g`, and this is the step of Milne's proof
of his Lemma I.10.6 in which `T_ℓ α = 0` gives `α(P) = 0` for every point `P` of `ℓ`-power order.

Source: J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008), Chapter I, p. 44, and
Lemma 10.6 with its proof, p. 45. -/
theorem map_eq_zero_iff
    (hcard : ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ A ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r)
    {B : Type*} [AddCommGroup B] (f : A →+ B) :
    map (p := p) f = 0 ↔ ∀ n : ℕ, ∀ a ∈ Submodule.torsionBy ℤ A ((p ^ n : ℕ) : ℤ), f a = 0 := by
  constructor
  · intro h n a ha
    obtain ⟨x, hx⟩ := exists_coe_eq_of_natCard_torsionBy_pow_eq hcard ha
    have hx0 := congrArg (fun y : _root_.TateModule p B => (y : ℕ → B) n) (DFunLike.congr_fun h x)
    simpa [map_apply_coe, hx] using hx0
  · intro h
    refine AddMonoidHom.ext fun x => Subtype.ext (funext fun n => ?_)
    have hx := _root_.TateModule.proj_mem_torsionBy n x
    rw [_root_.TateModule.proj_apply] at hx
    simp [map_apply_coe, h n _ hx]

end MathlibExt.Algebra.Module.Torsion.TateModule
