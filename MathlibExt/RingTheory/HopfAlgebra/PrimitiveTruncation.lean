/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.HopfAlgebra.Primitive
public import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.CharP.Algebra

/-!
# The height of a truncated polynomial cohomology algebra with primitive generator

In a truncated polynomial algebra with an even-degree generator, or in characteristic two,
the tensor square uses ordinary multiplication. The primitive diagonal must respect the
truncating relation. This gives the obstruction in Hatcher's example, before imposing any
further conditions on a possible space realizing the algebra.

## References

* Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §3.C, Examples 3C.1 and 3C.3, printed pp. 283–285.
-/

public noncomputable section

open Polynomial TensorProduct
open scoped TensorProduct

namespace AdjoinRoot.PrimitiveTruncation

variable (K : Type*) [Field K] (n : ℕ)

local notation "A" => AdjoinRoot ((X : K[X]) ^ n)
local notation "t" => AdjoinRoot.root ((X : K[X]) ^ n)

lemma root_pow_height : t ^ n = 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow]; exact AdjoinRoot.mk_self

-- The monic power basis, indexed directly by the truncation height.
def powerBasisFin : Module.Basis (Fin n) K A :=
  (AdjoinRoot.powerBasis' (monic_X_pow (R := K) n)).basis.reindex (finCongr (by simp))

lemma basis_apply (i : Fin n) : powerBasisFin K n i = t ^ (i : ℕ) := by
  unfold powerBasisFin
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]; rfl

lemma repr_pow (k : ℕ) (i : Fin n) :
    ((powerBasisFin K n).repr (t ^ k)) i = if k = i.val then 1 else 0 := by
  by_cases hk : k < n
  · rw [← basis_apply K n ⟨k, hk⟩, Module.Basis.repr_self_apply]; simp [Fin.ext_iff]
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hk)
    simp [pow_add, root_pow_height, show n + a ≠ i.val by omega]

abbrev coord (i j : Fin n) := ((powerBasisFin K n).tensorProduct (powerBasisFin K n)).coord (i, j)

private lemma coord_tmul (i j : Fin n) (a b : ℕ) :
    coord K n i j ((t ^ a) ⊗ₜ[K] (t ^ b)) =
      if a = i.val ∧ b = j.val then 1 else 0 := by
  rw [Module.Basis.coord_apply, Module.Basis.tensorProduct_repr_tmul_apply, repr_pow, repr_pow]
  split_ifs <;> simp_all

abbrev primitiveTensor : A ⊗[K] A := t ⊗ₜ[K] (1 : A) + (1 : A) ⊗ₜ[K] t

private lemma expand (k : ℕ) : primitiveTensor K n ^ k =
    ∑ a ∈ Finset.range (k + 1), k.choose a • ((t ^ a) ⊗ₜ[K] (t ^ (k - a))) := by
  rw [primitiveTensor, add_pow]
  apply Finset.sum_congr rfl
  intro a _
  simp [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, mul_comm]

/-- **Mixed coefficients of a primitive diagonal power.** In the tensor square of
$A=K[t]/(t^n)$ over a field $K$, the coefficient of $t^i\otimes t^j$, for $i,j<n$, in
$(t\otimes1+1\otimes t)^k$ is $\binom{k}{i}$ if $i+j=k$ and zero otherwise. The
multiplication here is the ordinary tensor multiplication (as for a generator of even degree,
or in characteristic two).

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Examples 3C.1 and 3C.3, printed p. 284, for the binomial
expansion and its mixed terms at the truncating power. The coordinate formula is derived here. -/
theorem mixedCoefficient (i j : Fin n) (k : ℕ) :
    coord K n i j (primitiveTensor K n ^ k) =
      if i.val + j.val = k then (k.choose i : K) else 0 := by
  rw [expand, map_sum]
  simp_rw [map_nsmul, coord_tmul]
  by_cases h : i.val + j.val = k
  · rw [ite_eq_left h, Finset.sum_eq_single i.val]
    · simp [show k - i.val = j.val by omega]
    · intro a _ hne; simp [hne]
    · simp [show i.val < k + 1 by omega]
  · rw [ite_eq_right h]; apply Finset.sum_eq_zero
    intro a ha
    have ha' := Finset.mem_range.mp ha
    rw [ite_eq_right (by omega), nsmul_zero]

private lemma tensorCharP (p : ℕ) [CharP K p] (hn : 0 < n) : CharP (A ⊗[K] A) p := by
  have : Nontrivial (A ⊗[K] A) := by
    let b := (powerBasisFin K n).tensorProduct (powerBasisFin K n)
    let i : Fin n := ⟨0, hn⟩
    exact ⟨b (i, i), 0, b.ne_zero _⟩
  exact charP_of_injective_algebraMap (algebraMap K _).injective p

lemma primePower_nil (p r : ℕ) [Fact p.Prime] [CharP K p] :
    primitiveTensor K (p ^ r) ^ (p ^ r) = 0 := by
  have := tensorCharP K (p ^ r) p (pow_pos (Fact.out : p.Prime).pos r)
  simp [primitiveTensor, add_pow_char_pow, Algebra.TensorProduct.tmul_pow, root_pow_height]

private def evaluate {S : Type*} [CommRing S] [Algebra K S] (s : S) (h : s ^ n = 0) : A →ₐ[K] S :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId K S) s (by simpa using h)

private lemma evaluate_root {S : Type*} [CommRing S] [Algebra K S] (s : S) (h : s ^ n = 0) :
    evaluate K n s h t = s := AdjoinRoot.liftAlgHom_root ..

private lemma interior_vanish (d : A →ₐ[K] A ⊗[K] A) (hd : d t = primitiveTensor K n) :
    ∀ i : ℕ, 0 < i → i < n → (n.choose i : K) = 0 := by
  intro i hi hn
  have h : primitiveTensor K n ^ n = 0 := by rw [← hd, ← map_pow, root_pow_height, map_zero]
  have e := mixedCoefficient K n ⟨i, hn⟩ ⟨n - i, by omega⟩ n
  rw [h, map_zero] at e
  simpa [Nat.add_sub_of_le hn.le] using e.symm

def diagonal (h : primitiveTensor K n ^ n = 0) := evaluate K n _ h
def augmentation (hn : n ≠ 0) : A →ₐ[K] K := evaluate K n 0 (zero_pow hn)
def negation : A →ₐ[K] A := evaluate K n (-t) (by
  rw [← neg_one_mul, mul_pow, root_pow_height, mul_zero])

lemma diagonal_t (h) : diagonal K n h t = primitiveTensor K n := evaluate_root ..
lemma augmentation_t (hn) : augmentation K n hn t = 0 := evaluate_root ..
lemma negation_t : negation K n t = -t := evaluate_root ..

/-- **The primitive relation supplies the Hopf axioms.** Let $A=K[t]/(t^n)$ for a field $K$
and $n>0$. If $(t\otimes1+1\otimes t)^n=0$ in its ordinary tensor square, there is a Hopf
structure on $A$ with the primitive coproduct on $t$, augmentation at zero, and antipode
induced by $t\mapsto-t$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.3, printed p. 284, for the primitive relation.
The coassociative and antipode-equipped construction is derived here. -/
@[expose, instance_reducible]
def hopfOfNil (hn : n ≠ 0) (h : primitiveTensor K n ^ n = 0) : HopfAlgebra K A := by
  letI : Bialgebra K A := by
    apply Bialgebra.ofAlgHom (diagonal K n h) (augmentation K n hn)
    all_goals apply AdjoinRoot.algHom_ext
    · simp [diagonal_t, primitiveTensor, TensorProduct.add_tmul, TensorProduct.tmul_add,
        Algebra.TensorProduct.one_def, add_assoc]
    · simp [diagonal_t, primitiveTensor, augmentation_t]
    · simp [diagonal_t, primitiveTensor, augmentation_t]
  apply HopfAlgebra.ofAlgHom (negation K n)
  all_goals
    apply AdjoinRoot.algHom_ext
    change (Algebra.TensorProduct.lift _ _ (fun _ _ => Commute.all _ _) (diagonal K n h t)) =
      (Algebra.ofId K A) (augmentation K n hn t)
    simp [diagonal_t, primitiveTensor, negation_t, augmentation_t]

/-- **A primitive diagonal is the coproduct of the resulting Hopf algebra.** Suppose an
algebra map from $K[t]/(t^n)$ to its ordinary tensor square takes $t$ to $t\otimes1+1\otimes t$,
where $K$ is a field and $n>0$. No coalgebra axioms are required of the given map.
The primitive relation then holds, and the constructed Hopf coproduct agrees with the given
map on every element.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, printed p. 284: Example 3C.3 for the primitive relation, and
the remark after Example 3C.2, that the product fixes the coproduct of an algebra generated by
primitive elements, for the agreement with the given map. -/
theorem extends_diagonal (hn : n ≠ 0) (d : A →ₐ[K] A ⊗[K] A) (hd : d t = primitiveTensor K n) :
    ∃ h : primitiveTensor K n ^ n = 0,
      (letI := hopfOfNil K n hn h; Bialgebra.comulAlgHom K A) = d := by
  have h : primitiveTensor K n ^ n = 0 := by rw [← hd, ← map_pow, root_pow_height, map_zero]
  exact ⟨h, AdjoinRoot.algHom_ext ((diagonal_t K n h).trans hd.symm)⟩

/-- **Hopf structure on the allowed primitive truncations.** If $K$ is a field of prime
characteristic $p$, the algebra $K[t]/(t^{p^r})$ admits a Hopf algebra structure with
coproduct $t\mapsto t\otimes1+1\otimes t$, counit $t\mapsto0$ and antipode $t\mapsto-t$.
The tensor product has ordinary multiplication, as for a generator of even degree or in
characteristic two.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.3, printed p. 284, for existence of the primitive
diagonal. The counit and antipode in this presentation are given explicitly here. -/
@[expose, instance_reducible]
def primePowerHopf (p r : ℕ) [Fact p.Prime] [CharP K p] :
    HopfAlgebra K (AdjoinRoot ((X : K[X]) ^ (p ^ r))) :=
  hopfOfNil K (p ^ r) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (primePower_nil K p r)

section PrimePower

variable (p r : ℕ) [Fact p.Prime] [CharP K p]
local notation "B" => AdjoinRoot ((X : K[X]) ^ (p ^ r))
local notation "z" => AdjoinRoot.root ((X : K[X]) ^ (p ^ r))
attribute [local instance] primePowerHopf

@[simp] lemma comul_root : Bialgebra.comulAlgHom K B z = primitiveTensor K (p ^ r) :=
  diagonal_t K _ (primePower_nil K p r)

@[simp] lemma counit_root : Bialgebra.counitAlgHom K B z = 0 :=
  augmentation_t K _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

@[simp] lemma antipode_root : HopfAlgebra.antipode K z = -z := negation_t K _

lemma root_isPrimitive : Bialgebra.IsPrimitiveElem K z :=
  Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul.mpr (by
    change Bialgebra.comulAlgHom K B z = _
    rw [comul_root, primitiveTensor, add_comm])

private lemma frobenius_isPrimitive (s : ℕ) : Bialgebra.IsPrimitiveElem K (z ^ (p ^ s)) := by
  apply Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul.mpr
  change Bialgebra.comulAlgHom K B (z ^ (p ^ s)) = _
  have := tensorCharP K (p ^ r) p (pow_pos (Fact.out : p.Prime).pos r)
  rw [map_pow, comul_root]
  simp [primitiveTensor, add_pow_char_pow, Algebra.TensorProduct.tmul_pow, add_comm]

private lemma coeff_comul (v : B) (i j k : Fin (p ^ r)) (h : i.val + j.val = k.val) :
    coord K (p ^ r) i j (Bialgebra.comulAlgHom K B v) =
      (powerBasisFin K (p ^ r)).repr v k * (k.val.choose i.val : K) := by
  let b := powerBasisFin K (p ^ r)
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, b, basis_apply, map_pow, comul_root, mixedCoefficient, h]
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hne; simp [show k.val ≠ l.val from fun e => hne (Fin.ext e.symm)]
  · simp

/-- **Primitive classes in the prime-power truncation.** Let $K$ have prime characteristic $p$
and let $r\geq0$. Give $K[t]/(t^{p^r})$ its Hopf structure as an algebra over the field $K$,
with $t$ primitive and ordinary tensor multiplication.
An element is primitive exactly when every nonzero coefficient in its unique representative of
degree less than $p^r$ has exponent a power of $p$. In particular no constant term is allowed.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.3, printed p. 284, for the prime-power Hopf
algebra. The full primitive subspace in its power basis is determined here. -/
theorem primitive_iff_support (v : B) : Bialgebra.IsPrimitiveElem K v ↔
    ∀ k : Fin (p ^ r), (powerBasisFin K (p ^ r)).repr v k ≠ 0 → ∃ s : ℕ, k.val = p ^ s := by
  let b := powerBasisFin K (p ^ r)
  constructor
  · intro hv k hne
    have com : Bialgebra.comulAlgHom K B v = 1 ⊗ₜ[K] v + v ⊗ₜ[K] 1 := hv.comul_eq_tmul_add_tmul
    have bo (i : Fin (p ^ r)) : b.repr (1 : B) i = if 0 = i.val then 1 else 0 := by
      simpa [b] using repr_pow K (p ^ r) 0 i
    have cyl (i j : Fin (p ^ r)) (e : i.val + j.val = k.val) := coeff_comul K p r v i j k e
    simp only [com, map_add, Module.Basis.coord_apply,
      Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul] at cyl
    change ∀ i j : Fin (p ^ r), i.val + j.val = k.val →
      b.repr v j * b.repr 1 i + b.repr 1 j * b.repr v i = b.repr v k * _ at cyl
    have hk : 0 < k.val := by
      by_contra! hn
      have hz : k.val = 0 := by omega
      have eq := cyl k k (by omega)
      apply hne
      change b.repr v k = 0
      simpa [bo, hz] using eq
    refine ⟨_, Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat hk (fun i hi => ?_)⟩
    obtain ⟨hi₀, hi₁⟩ := Finset.mem_Icc.mp hi
    let l : Fin (p ^ r) := ⟨i, by omega⟩
    let m : Fin (p ^ r) := ⟨k.val - i, by omega⟩
    have eq := cyl l m (by dsimp [l, m]; omega)
    have hl : 0 ≠ l.val := by dsimp [l]; omega
    have hm : 0 ≠ m.val := by dsimp [m]; omega
    simp only [bo, ite_eq_right hl, ite_eq_right hm, mul_zero, zero_mul, add_zero] at eq
    exact Nat.modEq_zero_iff_dvd.mpr ((CharP.cast_eq_zero_iff K p _).mp
      ((mul_eq_zero.mp eq.symm).resolve_left hne))
  · intro h
    change v ∈ Coalgebra.skewPrimitive K (1 : B) 1
    rw [← b.sum_repr v]
    apply Submodule.sum_mem
    intro k _
    by_cases hk : b.repr v k = 0
    · simp [hk]
    · obtain ⟨s, hs⟩ := h k hk
      apply Submodule.smul_mem
      change (powerBasisFin K (p ^ r) k) ∈ Coalgebra.skewPrimitive K (1 : B) 1
      rw [basis_apply, Coalgebra.mem_skewPrimitive]
      rw [hs]
      exact frobenius_isPrimitive K p r s

/-- **Primitive monomials in a prime-power truncated Hopf algebra.** Over a field $K$ of
prime characteristic $p$, equip $K[t]/(t^{p^r})$ with the ordinary primitive coproduct.
For $0\leq k<p^r$, the monomial $t^k$ is primitive if and only if $k$ is a power of $p$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Examples 3C.1 and 3C.3, printed p. 284, for the binomial
coproduct and prime-power test. The classification below the truncation is derived here. -/
theorem pow_isPrimitive_iff {k : ℕ} (hk : k < p ^ r) :
    Bialgebra.IsPrimitiveElem K (z ^ k) ↔ ∃ s : ℕ, k = p ^ s := by
  constructor
  · intro h
    apply (primitive_iff_support K p r _).mp h ⟨k, hk⟩
    simp [repr_pow]
  · rintro ⟨s, rfl⟩; exact frobenius_isPrimitive K p r s

/-- **Maps out of the primitive truncated Hopf algebra.** Let $K$ be a field of
characteristic $p>0$, with $p$ prime, and give $A=K[t]/(t^{p^r})$ the primitive Hopf
structure, with ordinary tensor multiplication. For every commutative $K$-bialgebra $C$,
evaluation at $t$ is a bijection from bialgebra maps $A\to C$ to primitive elements $y$
in $C$ satisfying $y^{p^r}=0$. Maps are not required to preserve a grading.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.3, printed p. 284, for the primitive truncation.
The universal property for bialgebra maps is derived here. -/
def mapsEquiv (C : Type*) [CommRing C] [Bialgebra K C] :
    (B →ₐc[K] C) ≃ {y : C // Bialgebra.IsPrimitiveElem K y ∧ y ^ (p ^ r) = 0} where
  toFun f := ⟨f z, by simpa using (root_isPrimitive K p r).map f,
    by rw [← map_pow, root_pow_height, map_zero]⟩
  invFun y := by
    let f := evaluate K (p ^ r) y.val y.property.2
    have hf : f z = y.val := evaluate_root ..
    apply BialgHom.ofAlgHom f
    · apply AdjoinRoot.algHom_ext
      exact (congrArg (Bialgebra.counitAlgHom K C) hf).trans
        (y.property.1.counit_eq_zero.trans (counit_root K p r).symm)
    · apply AdjoinRoot.algHom_ext
      simp only [AlgHom.comp_apply, comul_root, primitiveTensor, map_add,
        Algebra.TensorProduct.map_tmul, hf, map_one]
      exact (add_comm ..).trans y.property.1.comul_eq_tmul_add_tmul.symm
  left_inv f := by
    apply BialgHom.coe_toAlgHom_injective
    apply AdjoinRoot.algHom_ext
    exact evaluate_root K (p ^ r) (f z) (by rw [← map_pow, root_pow_height, map_zero])
  right_inv y := Subtype.ext (evaluate_root K (p ^ r) y.val y.property.2)

@[simp] lemma mapsEquiv_apply {C : Type*} [CommRing C] [Bialgebra K C] (f : B →ₐc[K] C) :
    (mapsEquiv K p r C f).val = f z := by unfold mapsEquiv; rfl

@[simp] lemma mapsEquiv_symm_root {C : Type*} [CommRing C] [Bialgebra K C]
    (v : {y : C // Bialgebra.IsPrimitiveElem K y ∧ y ^ (p ^ r) = 0}) :
    (mapsEquiv K p r C).symm v z = v.val :=
  (mapsEquiv_apply K p r _).symm.trans
    (congrArg Subtype.val ((mapsEquiv K p r C).apply_symm_apply v))

end PrimePower

private def admitsDiagonal {C : Type*} [CommRing C] (alg : Algebra K C) (x : C) : Prop :=
  letI := alg
  ∃ d : C →ₐ[K] C ⊗[K] C, d x = x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] x

private lemma ofPrimitive {C : Type*} [CommRing C] [H : Bialgebra K C] (x : C)
    (hx : Bialgebra.IsPrimitiveElem K x) : admitsDiagonal K H.toAlgebra x :=
  ⟨Bialgebra.comulAlgHom K C, hx.comul_eq_tmul_add_tmul.trans (add_comm ..)⟩

private lemma hopf_diagonal (H : HopfAlgebra K A) (h : H.toAlgebra = AdjoinRoot.instAlgebra _)
    (hx : letI := H; Bialgebra.IsPrimitiveElem K t) :
    ∃ d : A →ₐ[K] A ⊗[K] A, d t = primitiveTensor K n :=
  (congrArg (fun alg => admitsDiagonal K alg t) h).mp
    (@ofPrimitive K _ A _ H.toBialgebra t hx)

/-- **The generator-degree condition on a diagonal.** In a commutative bialgebra over a
field $K$, the coproduct of $x$ has generator degree in this sense if it lies in the
$K$-span of $x\otimes1$ and $1\otimes x$. No condition on their coefficients is imposed.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Examples 3C.1 and 3C.3, printed p. 284, for the two possible
terms in the degree of a single positive-degree generator. -/
abbrev InGeneratorDegree {C : Type*} [CommRing C] [Bialgebra K C] (x : C) : Prop :=
  ∃ a b : K, Bialgebra.comulAlgHom K C x = (a • x) ⊗ₜ[K] (1 : C) + (1 : C) ⊗ₜ[K] (b • x)

/-- **A counital diagonal in the generator degree must be primitive.** Let $C$ be a
bialgebra over a field and let $x$ be nilpotent. If the coproduct of $x$ is a linear
combination of $x\otimes1$ and $1\otimes x$, then $x$ is primitive.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, printed pp. 283–284, for the unit equations and the
one-generator grading in Example 3C.3. The nilpotent-element formulation is derived here. -/
theorem primitive_of_generator_degree {C : Type*} [Ring C] [Bialgebra K C] (x : C)
    (hnil : IsNilpotent x) {a b : K} (h : Coalgebra.comul (R := K) x =
      (a • x) ⊗ₜ[K] (1 : C) + (1 : C) ⊗ₜ[K] (b • x)) : Bialgebra.IsPrimitiveElem K x := by
  have he : Bialgebra.counitAlgHom K C x = 0 := (hnil.map (Bialgebra.counitAlgHom K C)).eq_zero
  change Coalgebra.counit (R := K) x = 0 at he
  have l := congrArg (TensorProduct.rid K C) (Coalgebra.lTensor_counit_comul (R := K) x)
  have r := congrArg (TensorProduct.lid K C) (Coalgebra.rTensor_counit_comul (R := K) x)
  have hl : a • x = x := by simpa [h, he] using l
  have hr : b • x = x := by simpa [h, he] using r
  exact Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul.mpr (by rw [h, hl, hr, add_comm])

/-- **Admissible primitive Hopf structures on a polynomial truncation.** For a field $K$
and $n>0$, give $K[t]/(t^n)$ its usual coefficient algebra and give $t$ positive degree.
Require the coproduct of $t$ to lie in the span of $t\otimes1$ and $1\otimes t$, the two
terms of generator degree. In prime characteristic $p$ such a Hopf structure exists exactly
when $n=p^r$ for some $r\geq0$. This includes $n=1$, where the generator vanishes.
The ordinary tensor multiplication applies to even generator degrees or to characteristic two.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.3, printed p. 284. The construction also supplies
coassociativity, counit and antipode. -/
theorem exists_hopf_iff (p : ℕ) [Fact p.Prime] [CharP K p] (hn : 0 < n) :
    (∃ H : HopfAlgebra K A, H.toAlgebra = AdjoinRoot.instAlgebra _ ∧
      (letI := H; InGeneratorDegree K t)) ↔ ∃ r : ℕ, n = p ^ r := by
  constructor
  · rintro ⟨H, h, a, b, hdg⟩
    have hp := @primitive_of_generator_degree K _ A _ H.toBialgebra t
      ⟨n, root_pow_height K n⟩ a b hdg
    obtain ⟨d, hd⟩ := hopf_diagonal K n H h hp
    refine ⟨_, Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat hn fun i hi => ?_⟩
    obtain ⟨h₀, h₁⟩ := Finset.mem_Icc.mp hi
    exact Nat.modEq_zero_iff_dvd.mpr ((CharP.cast_eq_zero_iff K p _).mp
      (interior_vanish K n d hd i (by omega) (by omega)))
  · rintro ⟨r, rfl⟩
    refine ⟨primePowerHopf K p r, rfl, 1, 1, ?_⟩
    simpa only [one_smul] using comul_root K p r

/-- **No primitive truncated Hopf generator in characteristic zero.** For a field $K$ of
characteristic zero and $n>1$, there is no Hopf structure on $K[t]/(t^n)$ with its given
coefficient algebra and ordinary tensor multiplication whose coproduct of $t$ lies in the
span of $t\otimes1$ and $1\otimes t$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.3, printed p. 284, for an even-degree generator. -/
theorem no_hopf_charZero [CharZero K] (hn : 1 < n) :
    ¬ ∃ H : HopfAlgebra K A, H.toAlgebra = AdjoinRoot.instAlgebra _ ∧
      (letI := H; InGeneratorDegree K t) := by
  rintro ⟨H, ha, a, b, hdg⟩
  have hx := @primitive_of_generator_degree K _ A _ H.toBialgebra t
    ⟨n, root_pow_height K n⟩ a b hdg
  obtain ⟨d, hd⟩ := hopf_diagonal K n H ha hx
  have eq := interior_vanish K n d hd 1 (by decide) hn
  rw [Nat.choose_one_right, Nat.cast_eq_zero] at eq
  omega

end AdjoinRoot.PrimitiveTruncation
