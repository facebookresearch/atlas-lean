/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.LinearAlgebra.Unimodular
public import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.RingTheory.Ideal.Span

/-!
# Primitive cyclic summands detected by a pairing modulo torsion

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §3.3, Proposition 3.38, Corollary 3.39 and Example 3.40, printed
  p. 250. These results motivate the algebra below; we do not construct the topological pairing.
-/

public noncomputable section

open Function Module Submodule

namespace LinearMap.PairingModTorsion

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

local notation "T(" A ")" => Submodule.torsion R A
local notation "Q(" A ")" => A ⧸ Submodule.torsion R A

private lemma vanishes (f : Dual R M) : T(M) ≤ ker f := by
  intro x hx
  obtain ⟨a, ha⟩ := (mem_torsion_iff x).mp hx
  apply (mem_nonZeroDivisors_iff_left.mp a.property) (f x)
  change (a : R) • f x = 0
  rw [← map_smul, ← Submonoid.smul_def, ha, map_zero]

private lemma torsion_le (B : M →ₗ[R] N →ₗ[R] R) : T(M) ≤ ker B := by
  intro x hx; apply LinearMap.ext; intro y
  exact vanishes (B.flip y) hx

/-- **The induced pairing on both torsion quotients.**
A scalar-valued bilinear pairing of modules over a commutative ring induces a bilinear
pairing after quotienting each module by its torsion. Here torsion means the elements
annihilated by a non-zero-divisor of the ring. On quotient classes the value is the original
value on their representatives.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.3, Proposition 3.38, p. 250, for the integral cup pairing after
factoring out torsion. The construction for arbitrary commutative rings is derived here. -/
def induced (B : M →ₗ[R] N →ₗ[R] R) : Q(M) →ₗ[R] Q(N) →ₗ[R] R :=
  B.liftQ₂ T(M) T(N) (torsion_le B) (torsion_le B.flip)

@[simp] lemma induced_mk (B : M →ₗ[R] N →ₗ[R] R) (x : M) (y : N) :
    induced B ((T(M)).mkQ x) ((T(N)).mkQ y) = B x y := by rfl

private lemma dualPull_bijective : Bijective ((T(M)).mkQ.dualMap : Dual R Q(M) →ₗ[R] Dual R M) :=
  ⟨dualMap_injective_of_surjective (T(M)).mkQ_surjective, fun f =>
    ⟨(T(M)).liftQ f (vanishes f), LinearMap.ext fun _ => rfl⟩⟩

private lemma bijective_left_iff (B : M →ₗ[R] N →ₗ[R] R) :
    Bijective (induced B) ↔ ker B = T(M) ∧ Surjective B := by
  let f := (T(M)).liftQ B (torsion_le B)
  have comp : (T(N)).mkQ.dualMap ∘ induced B = f := by
    funext z; obtain ⟨x, rfl⟩ := (T(M)).mkQ_surjective z
    exact LinearMap.ext fun _ => rfl
  rw [← dualPull_bijective.of_comp_iff' (induced B), comp]
  constructor
  · rintro ⟨hi, hs⟩
    refine ⟨le_antisymm ?_ (torsion_le B), ?_⟩
    · intro x hx
      apply (Submodule.Quotient.mk_eq_zero _).mp
      apply hi
      exact hx.trans (map_zero f).symm
    · intro g; obtain ⟨z, hz⟩ := hs g; obtain ⟨x, rfl⟩ := (T(M)).mkQ_surjective z
      exact ⟨x, hz⟩
  · rintro ⟨hk, hs⟩
    refine ⟨ker_eq_bot.mp ((T(M)).ker_liftQ_eq_bot B (torsion_le B) hk.le), ?_⟩
    intro g; obtain ⟨x, rfl⟩ := hs g; exact ⟨(T(M)).mkQ x, rfl⟩

private lemma induced_flip (B : M →ₗ[R] N →ₗ[R] R) : induced B.flip = (induced B).flip := by
  apply LinearMap.ext; intro y; apply LinearMap.ext; intro x
  obtain ⟨u, rfl⟩ := (T(N)).mkQ_surjective y
  obtain ⟨v, rfl⟩ := (T(M)).mkQ_surjective x
  rfl

/-- **Recognizing perfectness after quotienting out torsion.**
Let $B:M\times N\to R$ be bilinear over a commutative ring. The pairing on the two
torsion quotients is perfect if and only if both maps $M\to N^*$ and $N\to M^*$ are
surjective and their kernels are precisely the torsion submodules of $M$ and $N$,
respectively. Torsion is taken with respect to the non-zero-divisors of $R$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.3, Proposition 3.38, p. 250, for nonsingularity on the torsion-free
quotients in integral cohomology. The criterion on the original modules is derived here. -/
theorem isPerfPair_iff (B : M →ₗ[R] N →ₗ[R] R) : (induced B).IsPerfPair ↔
    (ker B = T(M) ∧ Surjective B) ∧ (ker B.flip = T(N) ∧ Surjective B.flip) := by
  rw [← bijective_left_iff, ← bijective_left_iff, induced_flip]
  exact ⟨fun h => ⟨h.bijective_left, h.bijective_right⟩, fun h => ⟨h.1, h.2⟩⟩

-- The map R → Rx sending 1 to x. Only injectivity of this particular cyclic map is needed;
-- the ambient module itself may contain torsion.
private def spanEquiv (x : M) (hi : Injective (toSpanSingleton R M x)) : R ≃ₗ[R] R ∙ x :=
  (LinearEquiv.ofInjective _ hi).trans (LinearEquiv.ofEq _ _ (range_toSpanSingleton x))

private lemma spanEquiv_one (x : M) (hi : Injective (toSpanSingleton R M x)) :
    spanEquiv x hi 1 = ⟨x, mem_span_singleton_self x⟩ := Subtype.ext (one_smul R x)

private lemma summand_of_value {x : M} {f : Dual R M} (h : f x = 1) :
    Injective (toSpanSingleton R M x) ∧ IsCompl (R ∙ x) (ker f) := by
  have left : LeftInverse f (toSpanSingleton R M x) := fun r => by
    change f (r • x) = r; rw [map_smul, h, smul_eq_mul, mul_one]
  let e := spanEquiv x left.injective
  let g := e.toLinearMap.comp f
  have proj : ∀ y : R ∙ x, g y.val = y := by
    intro y; obtain ⟨r, rfl⟩ := e.surjective y
    exact congrArg e (left r)
  have hk : ker g = ker f := by
    ext z; exact e.map_eq_zero_iff
  exact ⟨left.injective, hk ▸ isCompl_of_proj proj⟩

private lemma value_of_summand {x : M} (hi : Injective (toSpanSingleton R M x)) {K : Submodule R M}
    (hK : IsCompl (R ∙ x) K) : IsUnimodular R x := by
  let e := spanEquiv x hi
  let p := (R ∙ x).projectionOnto K hK
  apply Module.isUnimodular_iff.mpr
  refine ⟨e.symm.toLinearMap.comp p, ?_⟩
  have hx : x ∈ R ∙ x := mem_span_singleton_self x
  change e.symm (p x) = 1
  rw [show p x = ⟨x, hx⟩ from (R ∙ x).projectionOnto_apply_left hK ⟨x, hx⟩,
    ← spanEquiv_one x hi]; exact e.symm_apply_apply _

/-- **The complement given by a normalized partner.**
Let $B:M\times N\to R$ be bilinear over a commutative ring. If $B(x,y)=1$, the map
$r\mapsto rx$ is injective and $M$ is the internal direct sum of $Rx$ and the kernel of
$B(-,y)$. This does not require that the full pairing be perfect.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.3, proof of Corollary 3.39, p. 250, for the integral splitting
criterion by a functional. The specific complement over a commutative ring is derived here. -/
theorem complement_of_pair_eq_one (B : M →ₗ[R] N →ₗ[R] R) {x : M} {y : N} (h : B x y = 1) :
    Injective (toSpanSingleton R M x) ∧ IsCompl (R ∙ x) (ker (B.flip y)) :=
  summand_of_value h

/-- **Cyclic direct summands detected by a complementary vector.**
Let $B:M\times N\to R$ be bilinear over a commutative ring. Assume every linear functional
on $M$ is represented by pairing with some vector of $N$. Then $x\in M$ freely generates
a rank-one direct summand of $M$ if and only if some $y\in N$ satisfies $B(x,y)=1$. A
partner is taken in $N$ itself rather than just in a torsion quotient.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.3, proof of Corollary 3.39, p. 250, for detection of integral
cyclic summands by a dual functional. The one-sided commutative-ring version is derived here. -/
theorem summand_iff_exists_pair_eq_one (B : M →ₗ[R] N →ₗ[R] R) (hs : Surjective B.flip) (x : M) :
    (Injective (toSpanSingleton R M x) ∧ ∃ K : Submodule R M, IsCompl (R ∙ x) K) ↔
      ∃ y : N, B x y = 1 := by
  constructor
  · rintro ⟨hi, K, hK⟩
    obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp (value_of_summand hi hK)
    obtain ⟨y, rfl⟩ := hs f; exact ⟨y, hf⟩
  · rintro ⟨y, hy⟩
    have h := complement_of_pair_eq_one B hy
    exact ⟨h.1, ker (B.flip y), h.2⟩

/-- **Integral cyclic summands before quotienting by torsion.**
Let $B:M\times N\to\mathbb Z$ be a bilinear pairing of abelian groups, perfect after
quotienting each group by torsion. Then $x\in M$ generates an infinite cyclic direct summand
of $M$ if and only if its pairing with some $y\in N$ is $1$ or $-1$. Neither group is
assumed torsion-free.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.3, Corollary 3.39 and its proof, p. 250, for the integral cup
pairing. The algebraic statement with perfectness modulo torsion as input is derived here. -/
theorem integral_summand_iff {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (B : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (hp : (induced B).IsPerfPair) (x : M) :
    (Injective (fun k : ℤ => k • x) ∧ ∃ K : Submodule ℤ M, IsCompl (ℤ ∙ x) K) ↔
      ∃ y : N, B x y = 1 ∨ B x y = -1 := by
  rw [show (fun k : ℤ => k • x) = toSpanSingleton ℤ M x from rfl,
    summand_iff_exists_pair_eq_one B ((isPerfPair_iff B).mp hp).2.2]
  constructor
  · rintro ⟨y, hy⟩; exact ⟨y, Or.inl hy⟩
  · rintro ⟨y, h | h⟩
    · exact ⟨y, h⟩
    · exact ⟨-y, by rw [map_neg, h, neg_neg]⟩

/-- **The value ideal for a cyclic complementary quotient.**
Let $B:M\times N\to R$ be a bilinear pairing over a commutative ring, and suppose the
class of $y$ generates $N$ modulo its non-zero-divisor torsion. For each $x\in M$ the
ideal of all values $B(x,z)$ is the principal ideal generated by $B(x,y)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.3, Example 3.40, p. 250, for evaluation against multiples of the
complementary power in projective space. The ideal statement modulo torsion is derived here. -/
theorem range_of_cyclic_quotient (B : M →ₗ[R] N →ₗ[R] R) (x : M) (y : N)
    (hy : R ∙ (T(N)).mkQ y = ⊤) : range (B x) = Ideal.span {B x y} := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    have hz : (T(N)).mkQ z ∈ R ∙ (T(N)).mkQ y := hy ▸ mem_top
    obtain ⟨r, hr⟩ := mem_span_singleton.mp hz
    apply mem_span_singleton.mpr; refine ⟨r, ?_⟩
    have e := congrArg (induced B ((T(M)).mkQ x)) hr
    simpa only [map_smul, induced_mk] using e
  · apply Ideal.span_le.mpr; rintro z (rfl : z = B x y); exact ⟨y, rfl⟩

/-- **A single complementary generator tests primitivity.**
For a scalar-valued bilinear pairing over a commutative ring $R$, assume every functional
on $M$ is represented and the class of $y$ generates $N$ modulo non-zero-divisor torsion.
Then $x$ freely generates a direct summand of $M$ exactly when $B(x,y)$ is a unit of $R$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.3, Corollary 3.39 and Example 3.40, p. 250, for the integral
cup-product argument with a complementary power. The ring and quotient formulation is derived here.
-/
theorem summand_iff_pair_isUnit (B : M →ₗ[R] N →ₗ[R] R) (hs : Surjective B.flip) (x : M) (y : N)
    (hy : R ∙ (T(N)).mkQ y = ⊤) :
    (Injective (toSpanSingleton R M x) ∧ ∃ K : Submodule R M, IsCompl (R ∙ x) K) ↔
      IsUnit (B x y) := by
  rw [summand_iff_exists_pair_eq_one B hs, ← Ideal.span_singleton_eq_top,
    ← range_of_cyclic_quotient B x y hy, Ideal.eq_top_iff_one]
  rfl

/-- **A nonzero vector has a normalized partner over a field.**
For a bilinear pairing of vector spaces over a field, assume that the left adjoint is
injective. A vector $x$ is nonzero if and only if some complementary vector pairs with
it to $1$. No finite-dimensionality is needed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.3, Corollary 3.39, p. 250, for the field-coefficient cup pairing.
The version assuming only left injectivity for arbitrary vector spaces is derived here. -/
theorem field_exists_pair_eq_one_iff {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (B : V →ₗ[F] W →ₗ[F] F) (hi : Injective B) (x : V) :
    (∃ y, B x y = 1) ↔ x ≠ 0 := by
  constructor
  · rintro ⟨y, h⟩ rfl
    exact zero_ne_one ((LinearMap.congr_fun (map_zero B) y).symm.trans h)
  · intro hx; exact (B x).surjective (fun e => hx (hi (e.trans (map_zero B).symm))) 1

end LinearMap.PairingModTorsion
