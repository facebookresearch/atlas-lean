/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Invariant subspaces of a cyclic matrix

Evaluation on a cyclic vector sends the polynomial ring onto the ambient space. The preimage
of an invariant subspace is an ideal containing the characteristic polynomial. The monic
polynomial generating that ideal gives the invariant subspace as the image of its evaluation
on the matrix; its degree is the codimension.
-/

namespace Matrix.CyclicInvariant

open Polynomial Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private noncomputable def ev (a : End K V) (v : V) : K[X] →ₗ[K] V :=
  (LinearMap.applyₗ (R := K) v).comp (aeval a).toLinearMap

private theorem ev_mul (a : End K V) (v : V) (p q : K[X]) :
    ev a v (p * q) = (aeval a p) (ev a v q) := by
  change (aeval a (p * q)) v = _
  rw [map_mul]; rfl

private noncomputable def preideal (a : End K V) (v : V) (L : Submodule K V)
    (hL : L ∈ a.invtSubmodule) : Ideal K[X] where
  __ := (L.comap (ev a v)).toAddSubmonoid
  smul_mem' p q hm := by
    change ev a v q ∈ L at hm
    change ev a v (p * q) ∈ L
    rw [ev_mul]; exact aeval_apply_smul_mem_of_le_comap hm p a hL

private theorem monic_gen (I : Ideal K[X]) {f : K[X]} (hf : f ≠ 0) (hm : f ∈ I) :
    ∃ g : K[X], g.Monic ∧ g ∣ f ∧ ∀ p : K[X], p ∈ I ↔ g ∣ p := by
  classical
  let u := Submodule.IsPrincipal.generator I
  have hd : u ∣ f := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp hm
  have hu : u ≠ 0 := fun h => hf (by simpa only [h, zero_dvd_iff] using hd)
  exact ⟨normalize u, monic_normalize hu, normalize_dvd_iff.mpr hd, fun p =>
    (Submodule.IsPrincipal.mem_iff_generator_dvd I).trans normalize_dvd_iff.symm⟩

/-- Compare two surjections from `K[X]` with the same kernel. -/
private theorem quotient_dim {W : Type*} [AddCommGroup W] [Module K W] (F : K[X] →ₗ[K] W)
    (hF : Function.Surjective F) (g : K[X]) (hker : ∀ p, F p = 0 ↔ g ∣ p) :
    finrank K W = g.natDegree := by
  let Q := (Ideal.Quotient.mkₐ K (Ideal.span {g})).toLinearMap
  have hk : F.ker = Q.ker := by
    ext p
    change F p = 0 ↔ AdjoinRoot.mk g p = 0
    rw [hker, AdjoinRoot.mk_eq_zero]
  let e := ((F.quotKerEquivOfSurjective hF).symm.trans (Submodule.quotEquivOfEq _ _ hk)).trans
    (Q.quotKerEquivOfSurjective (Ideal.Quotient.mkₐ_surjective K _))
  exact e.finrank_eq.trans finrank_quotient_span_eq_natDegree

private theorem codim (a : End K V) (v : V) (hv : Function.Surjective (ev a v))
    (L : Submodule K V) (g : K[X]) (hg : ∀ p, ev a v p ∈ L ↔ g ∣ p) :
    finrank K (V ⧸ L) = g.natDegree := by
  apply quotient_dim (L.mkQ.comp (ev a v)) (L.mkQ_surjective.comp hv) g
  intro p
  change L.mkQ (ev a v p) = 0 ↔ _
  exact (Submodule.Quotient.mk_eq_zero L).trans (hg p)

private theorem gen_exists [FiniteDimensional K V] (a : End K V) (v : V) (L : Submodule K V)
    (hL : L ∈ a.invtSubmodule) :
    ∃ g : K[X], g.Monic ∧ g ∣ a.charpoly ∧ ∀ p, ev a v p ∈ L ↔ g ∣ p := by
  apply monic_gen (preideal a v L hL) a.charpoly_monic.ne_zero
  change (aeval a a.charpoly) v ∈ L
  rw [a.aeval_self_charpoly]; exact L.zero_mem

private theorem ev_zero [FiniteDimensional K V] (a : End K V) (v : V)
    (hv : Function.Surjective (ev a v)) (p : K[X]) :
    ev a v p = 0 ↔ a.charpoly ∣ p := by
  obtain ⟨g, hg, hf, hp⟩ := gen_exists a v ⊥ (Module.End.invtSubmodule.bot_mem a)
  have hz (q : K[X]) : ev a v q = 0 ↔ g ∣ q := hp q
  have hd := quotient_dim (ev a v) hv g hz
  have he := eq_of_monic_of_dvd_of_natDegree_le hg a.charpoly_monic hf
    (by rw [a.charpoly_natDegree, hd])
  rw [he]; exact hz p

private theorem mem_image [FiniteDimensional K V] (a : End K V) (v : V)
    (hv : Function.Surjective (ev a v)) (g : K[X]) (hg : g ∣ a.charpoly) (p : K[X]) :
    ev a v p ∈ (aeval a g).range ↔ g ∣ p := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨q, rfl⟩ := hv x
    have hz : ev a v (p - g * q) = 0 := by rw [map_sub, ev_mul, hx, sub_self]
    exact (dvd_sub_left (dvd_mul_right g q)).mp (hg.trans ((ev_zero a v hv _).mp hz))
  · rintro ⟨q, rfl⟩
    exact ⟨ev a v q, (ev_mul a v _ _).symm⟩

private theorem stable_image (a : End K V) (g : K[X]) : (aeval a g).range ∈ a.invtSubmodule := by
  rintro _ ⟨x, rfl⟩
  refine ⟨a x, ?_⟩
  have h := congrArg (fun p : K[X] => (aeval a p) x) (mul_comm g X)
  simpa only [map_mul, aeval_X, mul_apply_eq_comp] using h

private abbrev Divisors (f : K[X]) (n k : ℕ) := {g : K[X] // g.Monic ∧ g ∣ f ∧ g.natDegree + k = n}
private abbrev Planes (a : End K V) (k : ℕ) :=
  {L : Submodule K V // L ∈ a.invtSubmodule ∧ finrank K L = k}

private theorem correspondence [FiniteDimensional K V] (a : End K V) (v : V)
    (hv : Function.Surjective (ev a v)) (n k : ℕ) (hn : finrank K V = n) :
    ∃ e : Divisors a.charpoly n k ≃ Planes a k, ∀ g, (e g).val = (aeval a g.val).range := by
  let tag (g : Divisors a.charpoly n k) : Planes a k := by
    let L := (aeval a g.val).range
    have hd := codim a v hv L g.val (mem_image a v hv g.val g.prop.2.1)
    have hs := L.finrank_quotient_add_finrank
    rw [hd, hn] at hs
    exact ⟨L, stable_image a g.val, by have := g.prop.2.2; omega⟩
  have hi : Function.Injective tag := by
    intro g h he
    have hr : (aeval a g.val).range = (aeval a h.val).range := congrArg Subtype.val he
    have H (p : K[X]) : g.val ∣ p ↔ h.val ∣ p := by
      rw [← mem_image a v hv g.val g.prop.2.1, ← mem_image a v hv h.val h.prop.2.1, hr]
    apply Subtype.ext
    exact eq_of_monic_of_associated g.prop.1 h.prop.1
      (associated_of_dvd_dvd ((H h.val).mpr dvd_rfl) ((H g.val).mp dvd_rfl))
  have ho : Function.Surjective tag := by
    intro L
    obtain ⟨g, hg, hgf, hgL⟩ := gen_exists a v L.val L.prop.1
    have hd := codim a v hv L.val g hgL
    have hs := L.val.finrank_quotient_add_finrank
    rw [hd, L.prop.2, hn] at hs
    refine ⟨⟨g, hg, hgf, hs⟩, Subtype.ext ?_⟩
    ext x
    obtain ⟨p, rfl⟩ := hv x
    exact (mem_image a v hv g hgf p).trans (hgL p).symm
  exact ⟨Equiv.ofBijective tag ⟨hi, ho⟩, fun _ => rfl⟩

end Matrix.CyclicInvariant

namespace Matrix

open Polynomial Module CyclicInvariant

/-- **Invariant subspaces of a cyclic matrix.** Let $A$ be cyclic of size $n$ over a field $K$,
with characteristic polynomial $f$. Sending a monic divisor $g$ of $f$ to the image of $g(A)$
gives a bijection from the divisors of degree $n-k$ to the $A$-invariant $k$-planes for $k\le n$.
The degree condition is written $\deg(g)+k=n$, so both sides are empty for $k>n$. The divisor
$1$ gives the whole space and $f$ gives zero; repeated factors are allowed.

Source: N. Aydin, P. Liu and B. Yoshino, *Polycyclic codes associated with trinomials: good codes
and open questions*, Designs, Codes and Cryptography 90 (2022), 1241–1269,
[DOI](https://doi.org/10.1007/s10623-022-01038-y), read in
[arXiv:2106.12065v1](https://arxiv.org/pdf/2106.12065v1#page=3), §2, Definition 2.1, pp. 2–3,
and the paragraph before Theorem 2.1, p. 3. For a fixed right polycyclic shift over a finite
field they identify the invariant codes with ideals modulo $f$ and give the monic generator degree
as the codimension (citing [11] for the generator polynomial). The image formulation for any cyclic
matrix over an arbitrary field is derived here. -/
public theorem exists_equiv_monicDivisors_invariantSubspaces {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hA : ∃ v : Fin n → K,
      Function.Surjective (fun p : K[X] => (aeval A.toLin' p) v)) (k : ℕ) :
    ∃ e : {g : K[X] // g.Monic ∧ g ∣ A.charpoly ∧ g.natDegree + k = n} ≃
        {L : Submodule K (Fin n → K) // L ∈ Module.End.invtSubmodule A.toLin' ∧ finrank K L = k},
      ∀ g, (e g).val = (aeval A.toLin' g.val).range := by
  obtain ⟨v, hv⟩ := hA
  rw [← Matrix.charpoly_toLin' A]
  exact correspondence A.toLin' v hv n k (finrank_fin_fun K)

end Matrix
