/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import Mathlib.Topology.Algebra.Valued.WithVal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Valuation.Integers
import Mathlib.Topology.Algebra.Valued.ValuedField

/-!
# The completion of a discretely valued field

Let $v$ be a rank-one discrete valuation on a field $K$ with valuation ring $A$ and uniformizer
$\pi$. `Valuation.discreteValuation_completion` states that the completion of $K$ for $v$ is
complete, that the extended valuation is discrete with the same value group, that its valuation
ring and maximal ideal are the closures of $A$ and of its maximal ideal, that $\pi$ generates the
completed maximal ideal, and that $A/\mathfrak m^n \to \hat A/\hat{\mathfrak m}^n$ is an isomorphism
for every $n \ge 1$.

The proof works directly with the extended valuation: its values are those of $v$
(`Valued.exists_coe_eq_v`), the closed and open balls of the completion are clopen, and the image
of $K$ is dense, which gives the two closures and the surjectivity of the quotient maps.

## References

* J. S. Milne, *Algebraic Number Theory*, version 3.08 (2020), “Completions in the
  nonarchimedean case”, p. 116, and Lemma 7.25.
-/

@[expose] public section

namespace Valuation

namespace DiscreteValuationCompletion

open MonoidWithZeroHom Topology

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-- **Extended valuation on the image of the field.** For a valuation $v$ on a field $K$ and
$a \in K$, the extension of $v$ to the completion of $K$ takes the value $v(a)$ at the image
of $a$. -/
private theorem extensionValuation_coe_toVal (a : K) :
    Valued.extensionValuation (K := WithVal v)
      ((WithVal.toVal v a : WithVal v) : v.Completion) = v a := by
  rw [Valued.extensionValuation_apply_coe, WithVal.valued_toVal]

/-- **Values of the extended valuation.** For a valuation $v$ on a field $K$, the extension of
$v$ to the completion of $K$ takes exactly the values of $v$. -/
private theorem range_extensionValuation :
    Set.range (Valued.extensionValuation (K := WithVal v) : v.Completion → Γ₀) =
      Set.range v := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨r, hr⟩ := Valued.exists_coe_eq_v (K := WithVal v) x
    exact ⟨WithVal.ofVal r, by rw [hr]; rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, extensionValuation_coe_toVal v a⟩

/-- **Value group of the extended valuation.** For a valuation $v$ on a field $K$, the
extension of $v$ to the completion of $K$ has the same value group as $v$. -/
private theorem valueGroup_extensionValuation :
    (Valued.extensionValuation (K := WithVal v) : Valuation v.Completion Γ₀).valueGroup =
      v.valueGroup := by
  have key : ∀ (L : Type _) [Field L] (u : Valuation L Γ₀),
      Units.val '' (u.valueGroup : Set Γ₀ˣ) = Set.range u \ {0} := fun L _ u => by
    simpa using valueGroup_eq_range (u : L →*₀ Γ₀)
  have hw := key _ (Valued.extensionValuation (K := WithVal v) : Valuation v.Completion Γ₀)
  rw [range_extensionValuation] at hw
  ext g
  have h : (g : Γ₀) ∈ Units.val '' ((Valued.extensionValuation (K := WithVal v) :
      Valuation v.Completion Γ₀).valueGroup : Set Γ₀ˣ) ↔
      (g : Γ₀) ∈ Units.val '' (v.valueGroup : Set Γ₀ˣ) := by
    rw [hw, key _ v]
  simpa only [Units.val_injective.mem_set_image, SetLike.mem_coe] using h

/-- **The extended valuation is discrete.** If $v$ is a rank-one discrete valuation on a
field $K$, then so is its extension to the completion of $K$. -/
private theorem isRankOneDiscrete_extensionValuation [v.IsRankOneDiscrete] :
    (Valued.extensionValuation (K := WithVal v) :
      Valuation v.Completion Γ₀).IsRankOneDiscrete := by
  obtain ⟨γ, h1, h2⟩ := IsRankOneDiscrete.exists_generator_lt_one v
  exact ⟨γ, by rw [valueGroup_extensionValuation]; exact h1, h2⟩

/-- **The generator of the value group is unchanged.** If $v$ is a rank-one discrete valuation
on a field $K$, the generator below $1$ of the value group of its extension to the completion
of $K$ is the generator below $1$ of the value group of $v$. -/
private theorem generator_extensionValuation [v.IsRankOneDiscrete]
    [(Valued.extensionValuation (K := WithVal v) :
      Valuation v.Completion Γ₀).IsRankOneDiscrete] :
    IsRankOneDiscrete.generator
        (Valued.extensionValuation (K := WithVal v) : Valuation v.Completion Γ₀) =
      IsRankOneDiscrete.generator v := by
  apply LinearOrderedCommGroup.Subgroup.genLTOne_unique_of_zpowers_eq
    (IsRankOneDiscrete.generator_lt_one _) (IsRankOneDiscrete.generator_lt_one v)
  rw [IsRankOneDiscrete.generator_zpowers_eq_valueGroup,
    IsRankOneDiscrete.generator_zpowers_eq_valueGroup, valueGroup_extensionValuation]

/-- **Powers of the maximal ideal by valuation.** Let $u$ be a rank-one discrete valuation on a
field $L$ with valuation ring $A$ and uniformizer $p \in A$. For $n \in \mathbb N$ and $x \in A$,
$x$ lies in the $n$-th power of the maximal ideal of $A$ if and only if $u(x) \le u(p)^n$. -/
private theorem mem_maximalIdeal_pow_iff {L : Type*} [Field L] (u : Valuation L Γ₀)
    [u.IsRankOneDiscrete] {p : u.valuationSubring} (hp : u.IsUniformizer (p : L)) (n : ℕ)
    (x : u.valuationSubring) :
    x ∈ IsLocalRing.maximalIdeal u.valuationSubring ^ n ↔ u (x : L) ≤ u (p : L) ^ n := by
  rw [IsUniformizer.is_generator hp, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    (Valuation.valuationSubring.integers u).dvd_iff_le]
  simp [map_pow]

end DiscreteValuationCompletion

open DiscreteValuationCompletion

/-- **The completion of a discretely valued field.** Let `v` be a nontrivial rank-one discrete
valuation on a field `K`, and let `π` be a uniformizer in its valuation ring `A`. The completion
of `K` for `v` is complete, and the extended valuation `w` is discrete with the same value group.
Its valuation ring `Ahat` and maximal ideal `mhat` are the closures of `A` and its maximal
ideal `m`.
The image of `π` generates `mhat`, and for every `n ≥ 1` the canonical map
`A ⧸ m ^ n → Ahat ⧸ mhat ^ n` is an isomorphism. In particular, the residue fields agree by taking
`n = 1`. The equations on quotient representatives specify the completion-induced maps.

Mathlib uses multiplicative valuations: `A = {a | v a ≤ 1}` and
`m = {a : A | v (a : K) < 1}`, and likewise for `Ahat` and `mhat`. These correspond to the additive
conditions `v(a) ≥ 0` and `v(a) > 0`. `IsRankOneDiscrete` includes nontriviality and rank one,
as in the source's discrete valuation. `Completion v` uses the uniform structure induced by `v`.

Source: J. S. Milne, *Algebraic Number Theory*, version 3.08 (2020),
“Completions in the nonarchimedean case”, p. 116, and Lemma 7.25,
https://www.jmilne.org/math/CourseNotes/ANT.pdf. -/
theorem discreteValuation_completion {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) [v.IsRankOneDiscrete]
    (π : v.valuationSubring) (hπ : v.IsUniformizer (π : K)) :
    let w : Valuation v.Completion Γ₀ := Valued.extensionValuation (K := WithVal v)
    let ι : K →+* v.Completion :=
      UniformSpace.Completion.coeRingHom.comp (WithVal.equiv v).symm.toRingHom
    let A := v.valuationSubring
    let Ahat := w.valuationSubring
    let m := IsLocalRing.maximalIdeal A
    let mhat := IsLocalRing.maximalIdeal Ahat
    let j : A →+* Ahat := (ι.comp A.subtype).codRestrict Ahat (by
      intro a
      change Valued.extensionValuation (K := WithVal v)
        ((WithVal.toVal v (a : K) : WithVal v) : v.Completion) ≤ 1
      rw [Valued.extensionValuation_apply_coe, WithVal.valued_toVal]
      exact a.property)
    (∀ a : K, w (ι a) = v a) ∧
      CompleteSpace v.Completion ∧ w.IsRankOneDiscrete ∧ w.valueGroup = v.valueGroup ∧
      (Ahat : Set v.Completion) = closure (ι '' (A : Set K)) ∧
      Ahat.subtype '' (mhat : Set Ahat) = closure ((ι.comp A.subtype) '' (m : Set A)) ∧
      mhat = Ideal.span {j π} ∧
      ∀ n : ℕ, 1 ≤ n → ∃ e : (A ⧸ m ^ n) ≃+* (Ahat ⧸ mhat ^ n),
        ∀ a : A, e (Ideal.Quotient.mk (m ^ n) a) = Ideal.Quotient.mk (mhat ^ n) (j a) := by
  intro w ι A Ahat m mhat j
  have hw : w.IsRankOneDiscrete := isRankOneDiscrete_extensionValuation v
  have hι : ∀ a : K, w (ι a) = v a := fun a => extensionValuation_coe_toVal v a
  have hdense : DenseRange (fun b : WithVal v => (b : v.Completion)) :=
    UniformSpace.Completion.denseRange_coe
  have hπw : w.IsUniformizer ((j π : Ahat) : v.Completion) := by
    rw [IsUniformizer.iff]
    change w (ι (π : K)) = _
    rw [hι, generator_extensionValuation v]
    exact hπ
  have hopenA : IsOpen (Ahat : Set v.Completion) := Valued.isOpen_integer v.Completion
  have hclosedA : IsClosed (Ahat : Set v.Completion) := Valued.isClosed_integer v.Completion
  have hlt : {x : v.Completion | w x < 1} =
      {x | (Valued.v : Valuation v.Completion Γ₀).restrict x < 1} := by
    ext x
    exact (Valuation.restrict_lt_one_iff _).symm
  have hopenM : IsOpen {x : v.Completion | w x < 1} := by
    rw [hlt]; exact Valued.isOpen_ball v.Completion 1
  have hclosedM : IsClosed {x : v.Completion | w x < 1} := by
    rw [hlt]; exact Valued.isClosed_ball v.Completion 1
  have hmhat : Ahat.subtype '' (mhat : Set Ahat) = {x : v.Completion | w x < 1} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (Valuation.mem_maximalIdeal_iff (v := w)).mp hy
    · intro hx
      exact ⟨⟨x, le_of_lt hx⟩, (Valuation.mem_maximalIdeal_iff (v := w)).mpr hx, rfl⟩
  have hpow : ∀ (n : ℕ) (a : A), j a ∈ mhat ^ n ↔ a ∈ m ^ n := fun n a => by
    rw [mem_maximalIdeal_pow_iff w hπw n (j a), mem_maximalIdeal_pow_iff v hπ n a]
    change w (ι (a : K)) ≤ w (ι (π : K)) ^ n ↔ _
    rw [hι, hι]
  refine ⟨hι, inferInstance, hw, valueGroup_extensionValuation v, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · intro x hx
      refine closure_mono ?_ (hdense.open_subset_closure_inter hopenA hx)
      rintro _ ⟨hy, b, rfl⟩
      refine ⟨WithVal.ofVal b, ?_, rfl⟩
      change v (WithVal.ofVal b) ≤ 1
      rw [← hι]
      exact hy
    · refine closure_minimal ?_ hclosedA
      rintro _ ⟨a, ha, rfl⟩
      change w (ι a) ≤ 1
      rw [hι]
      exact ha
  · rw [hmhat]
    apply le_antisymm
    · intro x hx
      refine closure_mono ?_ (hdense.open_subset_closure_inter hopenM hx)
      rintro _ ⟨hy, b, rfl⟩
      have hb : v (WithVal.ofVal b) < 1 := by
        rw [← hι]
        exact hy
      exact ⟨⟨WithVal.ofVal b, le_of_lt hb⟩, (Valuation.mem_maximalIdeal_iff (v := v)).mpr hb, rfl⟩
    · refine closure_minimal ?_ hclosedM
      rintro _ ⟨a, ha, rfl⟩
      change w (ι (a : K)) < 1
      rw [hι]
      exact (Valuation.mem_maximalIdeal_iff (v := v)).mp ha
  · exact IsUniformizer.is_generator hπw
  · intro n _
    have hle : m ^ n ≤ Ideal.comap j (mhat ^ n) := fun a ha => (hpow n a).mpr ha
    refine ⟨RingEquiv.ofBijective (Ideal.quotientMap (mhat ^ n) j hle) ⟨?_, ?_⟩, fun a => ?_⟩
    · exact Ideal.quotientMap_injective' (fun a ha => (hpow n a).mp (Ideal.mem_comap.mp ha))
    · intro z
      obtain ⟨y, rfl⟩ :=
        (Ideal.Quotient.mk_surjective : Function.Surjective (Ideal.Quotient.mk (mhat ^ n))) z
      have hc : v (π : K) ^ n ≠ 0 := pow_ne_zero _ hπ.val_ne_zero
      have hc1 : v (π : K) ^ n ≤ 1 := pow_le_one₀ zero_le (le_of_lt hπ.val_lt_one)
      have hS : IsOpen {z : v.Completion | w (z - (y : v.Completion)) < v (π : K) ^ n} := by
        have h0 := (Valued.isOpen_ball v.Completion
          ((Valued.v : Valuation v.Completion Γ₀).restrict (ι ((π : K) ^ n)))).preimage
          (continuous_id.sub continuous_const :
            Continuous fun z : v.Completion => z - (y : v.Completion))
        convert h0 using 1
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_preimage]
        rw [Valuation.restrict_lt_iff]
        change _ ↔ w _ < w (ι ((π : K) ^ n))
        rw [hι, map_pow]
        exact Iff.rfl
      obtain ⟨b, hb⟩ := hdense.exists_mem_open hS ⟨y, by
        change w ((y : v.Completion) - y) < _
        rw [sub_self, map_zero]
        exact zero_lt_iff.mpr hc⟩
      change w ((b : v.Completion) - y) < v (π : K) ^ n at hb
      have hy1 : w (y : v.Completion) ≤ 1 := y.2
      have hbA : v (WithVal.ofVal b) ≤ 1 := by
        rw [← hι]
        change w (b : v.Completion) ≤ 1
        calc w (b : v.Completion) = w (((b : v.Completion) - y) + y) := by rw [sub_add_cancel]
          _ ≤ max (w ((b : v.Completion) - y)) (w y) := w.map_add _ _
          _ ≤ 1 := max_le (le_trans (le_of_lt hb) hc1) hy1
      refine ⟨Ideal.Quotient.mk _ ⟨WithVal.ofVal b, hbA⟩, ?_⟩
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, mem_maximalIdeal_pow_iff w hπw n]
      change w ((b : v.Completion) - y) ≤ w (ι (π : K)) ^ n
      rw [hι]
      exact le_of_lt hb
    · rfl

end Valuation
