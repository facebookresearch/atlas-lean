/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Tactic.Choose

/-!
# Recovering the local factors of a ring product

A homomorphism from a finite product into a nonzero local ring selects one coordinate:
the standard idempotents sum to one, and a local ring has no nontrivial idempotents.
Applying this observation also to an inverse gives a permutation and factor isomorphisms.

## References

* Brian Conrad, Math 210B, *Canonicity of local decomposition of artinian rings*, §2,
  pp. 1–2, <https://math.stanford.edu/~conrad/210BPage/handouts/artindecomp.pdf>.
-/

namespace MathlibExt.NumberTheory

private lemma chooseFactor {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, CommRing (A i)]
    {B : Type*} [CommRing B] [IsLocalRing B] (f : (∀ i, A i) →+* B) :
    ∃ (i : ι) (g : A i →+* B), ∀ x, f x=g (x i) := by
  classical
  let := Fintype.ofFinite ι
  let e (i : ι) : ∀ j, A j := Pi.single i 1
  have de (i : ι) (x : ∀ j, A j) : e i*x=Pi.single i (x i) := by
    funext j; by_cases h : j=i
    · subst j; simp [e]
    · simp [e,h]
  have sum : ∑ i, e i=1 := Finset.univ_sum_single (1 : ∀ j, A j)
  obtain ⟨i,-,hu⟩ := IsLocalRing.exists_of_isUnit_sum (s := Finset.univ) (f := fun i ↦ f (e i))
    (by rw [← map_sum,sum,map_one]; exact isUnit_one)
  have idem : IsIdempotentElem (f (e i)) := by
    rw [IsIdempotentElem,← map_mul,de]; simp [e]
  have one : f (e i)=1 := (IsIdempotentElem.iff_eq_one_of_isUnit hu).mp idem
  have single (x : ∀ j, A j) : f (Pi.single i (x i))=f x := by rw [← de,map_mul,one,one_mul]
  let g : A i →+* B :=
    { toFun := fun a ↦ f (Pi.single i a)
      map_one' := one
      map_zero' := by simp
      map_add' := fun a b ↦ by rw [← map_add]; congr 1; funext k
                               by_cases h : k=i
                               · subst k; simp
                               · simp [h]
      map_mul' := fun a b ↦ by rw [← map_mul]; congr 1; funext k
                               by_cases h : k=i
                               · subst k; simp
                               · simp [h] }
  exact ⟨i,g,fun x ↦ (single x).symm⟩

private lemma fixed {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Nontrivial (A i)]
    {i j : ι} {f : A i →+* A j} (h : ∀ x : ∀ k, A k, f (x i)=x j) : i=j := by
  classical
  by_contra ne; have eq := h (Pi.single j 1); simp [ne] at eq

/-- **An isomorphism of finite products of local rings uniquely identifies the factors.**
Let $(A_i)_{i\in\iota}$ and $(B_j)_{j\in\kappa}$ be families of commutative local rings indexed
by finite types, and let $f:\prod_i A_i\to\prod_j B_j$ be a ring isomorphism. Then there is a
unique pair of a bijection $\sigma$ from the output indices $\kappa$ to the input indices
$\iota$ and ring isomorphisms $u_j:A_{\sigma(j)}\to B_j$ such that
$f(x)_j=u_j(x_{\sigma(j)})$ for every $x$ and every $j$.

Source: Brian Conrad, Math 210B, *Canonicity of local decomposition of artinian rings*,
§2, especially Lemma 2.3, pp. 1–2,
<https://math.stanford.edu/~conrad/210BPage/handouts/artindecomp.pdf>. The handout assumes
Artin local rings; the idempotent proof here does not need the Artinian hypothesis. -/
public theorem artin_local_factor_permutation {ι κ : Type*} [Finite ι] [Finite κ]
    (A : ι → Type*) (B : κ → Type*)
    [∀ i, CommRing (A i)] [∀ j, CommRing (B j)]
    [∀ i, IsLocalRing (A i)] [∀ j, IsLocalRing (B j)] (f : (∀ i, A i) ≃+* (∀ j, B j)) :
    ∃! data : Σ σ : κ ≃ ι, ∀ j, A (σ j) ≃+* B j,
      ∀ (x : ∀ i, A i) j, f x j=data.2 j (x (data.1 j)) := by
  classical
  choose s g hg using fun j ↦ chooseFactor ((Pi.evalRingHom B j).comp f.toRingHom)
  choose t h hh using fun i ↦ chooseFactor ((Pi.evalRingHom A i).comp f.symm.toRingHom)
  change ∀ j x, f x j=g j (x (s j)) at hg
  change ∀ i y, f.symm y i=h i (y (t i)) at hh
  have st (i : ι) : s (t i)=i := fixed (f := (h i).comp (g (t i))) (fun x ↦ by
    change h i (g (t i) _)=_; rw [← hg,← hh,f.symm_apply_apply])
  have ts (j : κ) : t (s j)=j := fixed (f := (g j).comp (h (s j))) (fun y ↦ by
    change g j (h (s j) _)=_; rw [← hh,← hg,f.apply_symm_apply])
  let σ : κ ≃ ι := ⟨s,t,ts,st⟩
  have bij (j : κ) : Function.Bijective (g j) := by
    constructor
    · intro a b eq; let x : ∀ i, A i := Pi.single (s j) a; let y : ∀ i, A i := Pi.single (s j) b
      have e : f x=f y := by
        funext k; rw [hg,hg]; by_cases h : k=j
        · subst k; simpa [x,y] using eq
        · have ne : s k ≠ s j := fun e ↦ h (σ.injective e); simp [x,y,ne]
      simpa [x,y] using congrFun (f.injective e) (s j)
    · intro b; let y : ∀ k, B k := Pi.single j b; refine ⟨f.symm y (s j),?_⟩
      rw [← hg,f.apply_symm_apply]; simp [y]
  let es (j : κ) : A (σ j) ≃+* B j := RingEquiv.ofBijective (g j) (bij j)
  refine ⟨⟨σ,es⟩,fun x j ↦ hg j x,?_⟩
  rintro ⟨υ,u⟩ hu
  have eq : υ=σ := by
    ext j; by_contra ne
    have z := (hu (Pi.single (σ j) 1) j).symm.trans (hg j _)
    change u j (Pi.single (σ j) 1 (υ j))=g j (Pi.single (σ j) 1 (σ j)) at z
    simp [ne] at z
  subst υ; congr 1; funext j; ext a
  have key := (hu (Pi.single (σ j) a) j).symm.trans (hg j _)
  simpa [es,σ] using key

end MathlibExt.NumberTheory
