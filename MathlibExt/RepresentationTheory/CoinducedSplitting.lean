/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# The coinduced embedding splits over the integers

For a monoid $G$ and a $G$-module $M$, let $M_*$ be the $G$-module of all maps $G \to M$, with
$(g\varphi)(x) = \varphi(xg)$, and let $\iota \colon M \to M_*$ send $m$ to the map $g \mapsto gm$.
The short exact sequence $0 \to M \to M_* \to M_*/\iota(M) \to 0$ splits as a sequence of abelian
groups, since evaluation at $1$ is a retraction of $\iota$, so it stays exact after tensoring over
$\mathbb{Z}$ with any abelian group.

## Main results

* `DistribMulAction.coinduced_embedding_splits`: $\iota$ is a homomorphism of $G$-modules, the map
  $\varphi \mapsto (\varphi(1), \varphi + \iota(M))$ is an isomorphism of abelian groups
  $M_* \cong M \times M_*/\iota(M)$, and the sequence stays exact after tensoring over $\mathbb{Z}$
  with any abelian group.

## Implementation notes

The maps $G \to M$ are Lean's functions `G → M` with their pointwise addition, and $\iota$ is
`AddMonoidHom.pi (DistribSMul.toAddMonoidHom M)`. The $G$-action on $M_*$ is written out where it
is used rather than given as an instance on `G → M`, which already carries the pointwise action.
The tensor products are over `ℤ`, with `AddMonoidHom.toIntLinearMap`.

## References

* [J. S. Milne, *Class Field Theory* (Chapter II, (12), p. 58; (15), p. 62; Lemma 1.37, p. 72;
  proof of Proposition 1.38, p. 73)][milne-cft-v4-03]
-/

@[expose] public section

universe v

open TensorProduct

namespace DistribMulAction

/-- **The coinduced embedding splits over the integers.** Let $G$ be a monoid, for instance a
group, and $M$ a $G$-module, that is, an abelian group on which $G$ acts by additive maps. Let
$M_*$ be the abelian group of all maps $\varphi \colon G \to M$, a $G$-module under
$(g\varphi)(x) = \varphi(xg)$. Let $\iota \colon M \to M_*$ send $m$ to the map
$\varphi_m \colon g \mapsto gm$, and let $M_\dagger = M_*/\iota(M)$ be the cokernel of $\iota$, with
quotient map $\pi \colon M_* \to M_\dagger$. Then:

* $\iota$ is a homomorphism of $G$-modules: $\varphi_{hm}(x) = \varphi_m(xh)$ for all $h, x \in G$
  and $m \in M$;
* the exact sequence $0 \to M \to M_* \to M_\dagger \to 0$ splits as a sequence of abelian groups:
  the map $\varphi \mapsto (\varphi(1), \pi(\varphi))$ is an isomorphism of abelian groups
  $M_* \cong M \times M_\dagger$, and it sends $\iota(m)$ to $(m, 0)$;
* consequently, for every abelian group $N$, the sequence
  $0 \to M \otimes N \to M_* \otimes N \to M_\dagger \otimes N \to 0$ of tensor products over
  $\mathbb{Z}$, with the maps $\iota \otimes \mathrm{id}_N$ and $\pi \otimes \mathrm{id}_N$, is
  exact.

Source: [J. S. Milne, *Class Field Theory* (Chapter II, (12), p. 58; (15), p. 62; Lemma 1.37 and its
proof, p. 72; proof of Proposition 1.38, p. 73)][milne-cft-v4-03], which states this for a group
$G$ and the exactness after tensoring for $G$-modules $N$. -/
theorem coinduced_embedding_splits (G M : Type*) [Monoid G] [AddCommGroup M]
    [DistribMulAction G M] :
    let ι : M →+ (G → M) := AddMonoidHom.pi (DistribSMul.toAddMonoidHom M)
    (∀ (h : G) (m : M) (x : G), ι (h • m) x = ι m (x * h)) ∧
      (∃ e : (G → M) ≃+ M × ((G → M) ⧸ ι.range),
        (∀ φ, e φ = (φ 1, (φ : (G → M) ⧸ ι.range))) ∧ ∀ m, e (ι m) = (m, 0)) ∧
      ∀ (N : Type v) [AddCommGroup N],
        Function.Injective (ι.toIntLinearMap.rTensor N) ∧
        Function.Exact (ι.toIntLinearMap.rTensor N)
          ((QuotientAddGroup.mk' ι.range).toIntLinearMap.rTensor N) ∧
        Function.Surjective ((QuotientAddGroup.mk' ι.range).toIntLinearMap.rTensor N) := by
  intro ι
  set π := QuotientAddGroup.mk' ι.range with hπ
  let s : (G → M) →+ M := Pi.evalAddMonoidHom (fun _ => M) 1
  have hs : ∀ m, s (ι m) = m := fun m => one_smul G m
  have hπι : ∀ m, π (ι m) = 0 := fun m => (QuotientAddGroup.eq_zero_iff _).2 ⟨m, rfl⟩
  have hexact : Function.Exact ι π := fun φ =>
    (QuotientAddGroup.eq_zero_iff φ).trans AddMonoidHom.mem_range
  have hsurj : Function.Surjective π := QuotientAddGroup.mk'_surjective _
  have hbij : Function.Bijective (s.prod π) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun φ hφ => ?_, fun p => ?_⟩
    · obtain ⟨m, rfl⟩ := (hexact φ).1 (congrArg Prod.snd hφ)
      have hm : s (ι m) = 0 := congrArg Prod.fst hφ
      rw [hs] at hm
      rw [hm, map_zero]
    · obtain ⟨ψ, hψ⟩ := hsurj p.2
      refine ⟨ψ - ι (s ψ) + ι p.1, Prod.ext ?_ ?_⟩
      · simp [hs]
      · simp [hπι, hψ]
  refine ⟨fun h m x => (mul_smul x h m).symm, ⟨AddEquiv.ofBijective (s.prod π) hbij,
    fun φ => rfl, fun m => Prod.ext (hs m) (hπι m)⟩, fun N _ => ⟨?_, ?_, ?_⟩⟩
  · refine Function.LeftInverse.injective (g := s.toIntLinearMap.rTensor N) fun x => ?_
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    have hcomp : s.toIntLinearMap ∘ₗ ι.toIntLinearMap = LinearMap.id :=
      LinearMap.ext fun m => hs m
    rw [hcomp, LinearMap.rTensor_id, LinearMap.id_apply]
  · exact rTensor_exact N hexact hsurj
  · exact LinearMap.rTensor_surjective N hsurj

end DistribMulAction
