/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import MathlibExt.Data.Nat.CeilSqrt
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization

/-!
# Baby-step giant-step evaluation of a diagonal linear map

For a ring automorphism `ρ`, the diagonal with index `i` multiplies `ρ ^ i` of the input
on the left by a known coefficient. Splitting `i = j + g * k` gives the algebraic sum
`bsgsLinearMap`. Algorithm 1 instead materializes the `g` baby steps in `bsgsCached` and
reuses them across all `h` blocks. Each coefficient is rotated *backwards* before the block
is rotated forwards. Equality requires `D ≤ g * h`, but neither commutativity nor periodicity.
For `D > 0`, `g = ⌈√D⌉` and `h = ⌈D/g⌉`, the cached schedule uses at most `2*g - 2` rotations
with positive exponents; this excludes offline coefficient precomputation.

In HElib, `m ≥ 2`, `p` is a prime not dividing `m`, and `r ≥ 1`. The substitution
`X ↦ X^t` acts on the cyclotomic quotient for each unit `t` modulo `m`. The factors
of the cyclotomic polynomial modulo `p^r` used for packing have degree equal to the order
of `p` modulo `m`. CRT and the chosen identifications of the factor rings give slot coordinates
over the first factor ring `E`. An arbitrary CRT isomorphism need not respect substitution.
The good/bad characterization assumes compatible `HypercubeCoordinates`: the readout in each
slot is the base readout translated by the Galois substitution. For finitely many columns,
`hypercubeCoordinatesOfCRT` constructs these coordinates from surjective readouts with
pairwise comaximal kernels and zero common kernel. For a chosen dimension, `C` indexes all
the other coordinates: each `c : C` labels one hypercolumn. With the requisite key-switching
matrices, the counted rotations in a good dimension are single substitutions (Algorithm 1). In a
bad dimension they count logical rotations, not substitutions or key switches (Algorithm 2).
The theorems concern plaintext algebra, not ciphertext noise or security.

Source: Shai Halevi and Victor Shoup, *Faster Homomorphic Linear Transformations in HElib*,
[authors' copy](https://shoup.net/papers/matmul.pdf), §§2.2–2.3, 3.1, 4.1, 6.3–6.4.
-/

@[expose] public section

namespace Cslib.Crypto.PPML.BabyStepGiantStepLinearMap

open Finset

/-- For a ring `R`, automorphism `ρ`, and left coefficients `κ`, sum the first `D`
weighted rotations of `v`. No condition is imposed on `κ` beyond the last diagonal. -/
def linearMap1D {R : Type*} [Ring R] (ρ : R ≃+* R) (D : ℕ) (κ : ℕ → R) (v : R) : R :=
  ∑ i ∈ range D, κ i * (ρ ^ i) v

/-- Evaluate `h` blocks of `g` diagonals of a ring automorphism `ρ` on `v`. In block `k`
undo the giant step on the coefficients `κ` before multiplication, setting entries with
`j + g*k ≥ D` to zero, then apply the giant step to the whole block. -/
def bsgsLinearMap {R : Type*} [Ring R] (ρ : R ≃+* R) (D g h : ℕ) (κ : ℕ → R) (v : R) : R :=
  ∑ k ∈ range h, (ρ ^ (g * k)) (∑ j ∈ range g,
    (if j + g * k < D then (ρ.symm ^ (g * k)) (κ (j + g * k)) else 0) * (ρ ^ j) v)

/-- The cached schedule for `h` blocks of width `g`: tabulate the `g` baby rotations of `v`
once, use only table lookups inside each block, and ignore coefficient indices at least `D`. -/
def bsgsCached {R : Type*} [Ring R] (ρ : R ≃+* R) (D g h : ℕ) (κ : ℕ → R) (v : R) : R :=
  let baby := Vector.ofFn fun j : Fin g => (ρ ^ j.val) v
  ∑ k ∈ range h, (ρ ^ (g * k)) (∑ j : Fin g,
    (if j.val + g * k < D then (ρ.symm ^ (g * k)) (κ (j.val + g * k)) else 0) * baby[j.val])

/-- Materializing the baby steps preserves the algebraic block sum for all dimensions,
coefficients, ring automorphisms, and inputs; the comparison requires no coverage hypothesis. -/
theorem bsgsCached_eq_bsgsLinearMap {R : Type*} [Ring R] (ρ : R ≃+* R) (D g h : ℕ)
    (κ : ℕ → R) (v : R) : bsgsCached ρ D g h κ v = bsgsLinearMap ρ D g h κ v := by
  simp only [bsgsCached, bsgsLinearMap, Vector.getElem_ofFn, ← Fin.sum_univ_eq_sum_range]

private theorem sum_blocks {A : Type*} [AddCommMonoid A] (f : ℕ → A) (g h : ℕ) :
    (∑ k ∈ range h, ∑ j ∈ range g, f (j + g * k)) = ∑ i ∈ range (g * h), f i := by
  induction h with
  | zero => simp
  | succ h ih => rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]; simp [Nat.add_comm]

/-- Any `g` by `h` rectangle covering the first `D` diagonals evaluates exactly the direct
sum, for every ring automorphism, coefficient sequence and input. -/
theorem bsgsLinearMap_eq_linearMap1D {R : Type*} [Ring R] (ρ : R ≃+* R) {D g h : ℕ}
    (hD : D ≤ g * h) (κ : ℕ → R) (v : R) : bsgsLinearMap ρ D g h κ v = linearMap1D ρ D κ v := by
  let f (i : ℕ) := if i < D then κ i * (ρ ^ i) v else 0
  calc
    _ = ∑ k ∈ range h, ∑ j ∈ range g, f (j + g * k) := by
      refine sum_congr rfl fun k _ => ?_
      rw [map_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases hij : j + g * k < D
      · simp only [hij, ite_true, f, map_mul]
        change (ρ ^ (g * k)) ((ρ⁻¹ ^ (g * k)) _) * _ = _
        rw [inv_pow, RingAut.inv_apply, RingEquiv.apply_symm_apply, ← RingAut.mul_apply,
          ← pow_add, Nat.add_comm (g * k)]
      · simp [f, hij]
    _ = ∑ i ∈ range (g * h), f i := sum_blocks f g h
    _ = _ := by
      symm
      apply sum_subset_zero_on_sdiff (range_mono hD)
      · intro i hi
        simp [f, mt mem_range.mpr (mem_sdiff.mp hi).2]
      · intro i hi
        simp [f, mem_range.mp hi]

/-- The ceiling of the square root of `D`, with value zero at the empty dimension. -/
def bsgsBabySteps (D : ℕ) : ℕ := MathlibExt.Data.Nat.ceilSqrt D

/-- The number of width-`g` blocks needed to cover `D` entries for `g > 0`.
At `g = 0` Mathlib's natural ceiling division returns zero. -/
def bsgsGiantSteps (D g : ℕ) : ℕ := D ⌈/⌉ g

/-- The square of the ceiling square root covers `D`, including `D = 0`. -/
theorem le_bsgsBabySteps_sq (D : ℕ) : D ≤ bsgsBabySteps D ^ 2 :=
  MathlibExt.Data.Nat.le_ceilSqrt_sq D

/-- For positive `D`, one fewer baby step has square strictly less than `D`. -/
theorem bsgsBabySteps_pred_sq_lt {D : ℕ} (hD : 0 < D) : (bsgsBabySteps D - 1) ^ 2 < D :=
  MathlibExt.Data.Nat.ceilSqrt_pred_sq_lt hD

/-- For a positive width `g`, at most `h` giant steps suffice if and only if the `g` by `h`
rectangle covers `D`. Thus the ceiling division is the least covering block count. -/
theorem bsgsGiantSteps_le_iff {D g h : ℕ} (hg : 0 < g) : bsgsGiantSteps D g ≤ h ↔ D ≤ g * h :=
  ceilDiv_le_iff_le_mul hg

/-- For every `D` and positive `g`, the chosen number of giant steps covers the input. -/
theorem le_mul_bsgsGiantSteps (D : ℕ) {g : ℕ} (hg : 0 < g) : D ≤ g * bsgsGiantSteps D g :=
  (bsgsGiantSteps_le_iff hg).mp le_rfl

/-- With ceiling-square-root width and ceiling-division height, baby-step giant-step
evaluation equals the direct map for every ring automorphism, including the empty map. -/
theorem bsgsLinearMap_sqrt_eq_linearMap1D {R : Type*} [Ring R] (ρ : R ≃+* R) (D : ℕ)
    (κ : ℕ → R) (v : R) :
    bsgsLinearMap ρ D (bsgsBabySteps D) (bsgsGiantSteps D (bsgsBabySteps D)) κ v =
      linearMap1D ρ D κ v := by
  apply bsgsLinearMap_eq_linearMap1D
  by_cases hD : D = 0
  · simp [hD]
  · exact le_mul_bsgsGiantSteps D (MathlibExt.Data.Nat.ceilSqrt_pos (Nat.pos_of_ne_zero hD))

/-- The square-root schedule uses at most as many blocks as baby steps, also at `D = 0`. -/
theorem bsgsGiantSteps_le_bsgsBabySteps (D : ℕ) :
    bsgsGiantSteps D (bsgsBabySteps D) ≤ bsgsBabySteps D := by
  by_cases hD : D = 0
  · subst D
    decide
  · have hg : 0 < bsgsBabySteps D := MathlibExt.Data.Nat.ceilSqrt_pos (Nat.pos_of_ne_zero hD)
    apply (bsgsGiantSteps_le_iff hg).mpr
    simpa only [pow_two] using le_bsgsBabySteps_sq D

/-- With positive width `g`, the cached schedule has `g - 1` positive baby indices and
`h - 1` positive giant indices, each with positive exponent `g*k`. These count applications,
not distinct ring automorphisms. For `g = 0` every giant exponent would instead be zero. -/
theorem rotation_counts {g : ℕ} (hg : 0 < g) (h : ℕ) :
    (#(Ioo 0 g), #(Ioo 0 h)) = (g - 1, h - 1) ∧ ∀ k ∈ Ioo 0 h, 0 < g * k :=
  ⟨by simp [Nat.card_Ioo], fun _ hk => Nat.mul_pos hg (mem_Ioo.mp hk).1⟩

/-- For the ceiling-square-root width `g` and corresponding ceiling-division height `h`,
the `g - 1` baby and `h - 1` giant rotations total at most `2*g - 2`. -/
theorem sqrt_rotation_bound (D : ℕ) :
    (bsgsBabySteps D - 1) + (bsgsGiantSteps D (bsgsBabySteps D) - 1) ≤
      2 * bsgsBabySteps D - 2 := by
  have := bsgsGiantSteps_le_bsgsBabySteps D
  omega

/-- The square-root schedule minimizes the total number of positive-index rotations among
all rectangular schedules covering a positive `D`; the minimizing rectangle need not be unique. -/
theorem sqrt_rotation_minimal {D a b : ℕ} (hD : 0 < D) (hab : D ≤ a * b) :
    (bsgsBabySteps D - 1) + (bsgsGiantSteps D (bsgsBabySteps D) - 1) ≤ (a - 1) + (b - 1) := by
  let g := bsgsBabySteps D
  let h := bsgsGiantSteps D g
  have hg : 0 < g := MathlibExt.Data.Nat.ceilSqrt_pos hD
  have hle : h ≤ g := bsgsGiantSteps_le_bsgsBabySteps D
  have hs : (g - 1) ^ 2 < D := bsgsBabySteps_pred_sq_lt hD
  suffices pair : ∀ x y : ℕ, x ≤ y → D ≤ x * y → g + h ≤ x + y by
    have ha : 0 < a := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hab; omega)
    have hb : 0 < b := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hab; omega)
    have hh : 0 < h := Nat.pos_of_ne_zero (fun hz => by
      have hc : D ≤ g * h := le_mul_bsgsGiantSteps D hg
      rw [hz, Nat.mul_zero] at hc
      omega)
    change g - 1 + (h - 1) ≤ _
    rcases le_total a b with h₁ | h₂
    · have := pair a b h₁ hab
      omega
    · have := pair b a h₂ (by simpa [Nat.mul_comm] using hab)
      omega
  intro x y hxy hcover
  by_cases hx : g ≤ x
  · omega
  have hy : g ≤ y := by
    by_contra! hy
    have := Nat.mul_le_mul (show x ≤ g - 1 by omega) (show y ≤ g - 1 by omega)
    rw [pow_two] at hs
    omega
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hy
  have hh : h ≤ x + z := (bsgsGiantSteps_le_iff hg).mpr (hcover.trans (by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm x g]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right z (by omega)) _))
  omega

open Polynomial

/-- HElib's plaintext ring in coefficient-first form: reduce coefficients modulo `p^r`,
then quotient by the `m`-th cyclotomic polynomial. HElib uses `m ≥ 2`, `p` prime coprime
to `m`, and `r ≥ 1`; the quotient itself makes sense for all three natural parameters. -/
abbrev PlaintextRing (m p r : ℕ) := AdjoinRoot (cyclotomic m (ZMod (p ^ r)))

private theorem cyclotomic_dvd_expand {A : Type*} [CommRing A] {m t : ℕ} (hm : 1 < m)
    (ht : t.Coprime m) : cyclotomic m A ∣ expand A t (cyclotomic m A) := by
  induction t using Nat.recOnMul with
  | zero => exact (hm.ne' (by simpa using ht)).elim
  | one => simp
  | prime q hq =>
    rw [cyclotomic_expand_eq_cyclotomic_mul hq (hq.coprime_iff_not_dvd.mp ht)]
    exact dvd_mul_left _ _
  | mul a b ha hb =>
    obtain ⟨ha', hb'⟩ := Nat.coprime_mul_iff_left.mp ht
    rw [expand_mul]
    exact dvd_trans (ha ha') (_root_.map_dvd (expand A a) (hb hb'))

private noncomputable def substHom {A : Type*} [CommRing A] {m : ℕ} (hm : 1 < m)
    (t : (ZMod m)ˣ) : AdjoinRoot (cyclotomic m A) →ₐ[A] AdjoinRoot (cyclotomic m A) :=
  let f := cyclotomic m A
  let x := AdjoinRoot.root f
  AdjoinRoot.liftAlgHom f (Algebra.ofId A (AdjoinRoot f)) (x ^ (t : ZMod m).val) (by
    change aeval (x ^ _) f = 0
    rw [← aeval_X_pow (R := A), ← aeval_comp, ← expand_eq_comp_X_pow,
      AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact cyclotomic_dvd_expand hm (ZMod.val_coe_unit_coprime t))

private theorem substHom_root {A : Type*} [CommRing A] {m : ℕ} (hm : 1 < m) (t : (ZMod m)ˣ) :
    substHom (A := A) hm t (AdjoinRoot.root _) = AdjoinRoot.root _ ^ (t : ZMod m).val :=
  AdjoinRoot.liftAlgHom_root ..

private theorem root_pow_dim (A : Type*) [CommRing A] (m : ℕ) :
    AdjoinRoot.root (cyclotomic m A) ^ m = 1 := by
  simpa [sub_eq_zero] using AdjoinRoot.mk_eq_zero.mpr (cyclotomic.dvd_X_pow_sub_one m A)

private theorem substHom_mul {A : Type*} [CommRing A] {m : ℕ} (hm : 1 < m) (s t : (ZMod m)ˣ) :
    (substHom (A := A) hm s).comp (substHom hm t) = substHom hm (s * t) := by
  have : NeZero m := ⟨by omega⟩
  apply AdjoinRoot.algHom_ext
  rw [AlgHom.comp_apply, substHom_root, map_pow, substHom_root, substHom_root, ← pow_mul]
  apply pow_eq_pow_of_modEq _ (root_pow_dim A m)
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simp

private theorem substHom_one {A : Type*} [CommRing A] {m : ℕ} (hm : 1 < m) :
    substHom (A := A) hm 1 = AlgHom.id _ _ := by
  have : Fact (1 < m) := ⟨hm⟩
  apply AdjoinRoot.algHom_ext
  simp [substHom_root, ZMod.val_one]

/-- For `m ≥ 2`, units modulo `m` act by polynomial substitutions on the cyclotomic
quotient over any commutative coefficient ring `A`. The unit `t` sends `X` to `X^t`;
in particular its inverse is substitution by the inverse unit. -/
@[no_expose] noncomputable def cyclotomicSubstitution (A : Type*) [CommRing A] {m : ℕ}
    (hm : 1 < m) :
    (ZMod m)ˣ →* (AdjoinRoot (cyclotomic m A) ≃+* AdjoinRoot (cyclotomic m A)) := by
  let θ (t : (ZMod m)ˣ) := (AlgEquiv.ofAlgHom (substHom (A := A) hm t) (substHom hm t⁻¹)
    (by rw [substHom_mul, mul_inv_cancel, substHom_one])
    (by rw [substHom_mul, inv_mul_cancel, substHom_one])).toRingEquiv
  refine MonoidHom.mk' θ fun s t => RingEquiv.ext fun x => ?_
  exact DFunLike.congr_fun (substHom_mul (A := A) hm s t).symm x

/-- On a polynomial representative `f`, substitution by `t` evaluates `f` at `X^t`
in the cyclotomic quotient, with its coefficients unchanged. -/
theorem cyclotomicSubstitution_mk {A : Type*} [CommRing A] {m : ℕ} (hm : 1 < m)
    (t : (ZMod m)ˣ) (f : A[X]) :
    cyclotomicSubstitution A hm t (AdjoinRoot.mk _ f) =
      aeval (AdjoinRoot.root (cyclotomic m A) ^ (t : ZMod m).val) f := by
  change substHom hm t (AdjoinRoot.mk _ f) = _
  simp only [substHom, AdjoinRoot.liftAlgHom_mk, aeval_def]
  rfl

/-- Let `p` be prime and coprime to `m`, and let `r > 0`. If the monic polynomial `F` divides
`Φₘ` over `ZMod (p^r)` and its reduction modulo `p` is irreducible, then `F` has degree equal
to the order of `p` modulo `m`. -/
theorem slotFactor_natDegree {m p r : ℕ} [Fact p.Prime] (hr : 0 < r) (hp : p.Coprime m)
    (F : (ZMod (p ^ r))[X]) (hmon : F.Monic)
    (hdiv : F ∣ cyclotomic m (ZMod (p ^ r)))
    (hirr : Irreducible (F.map (ZMod.castHom (dvd_pow_self p hr.ne') (ZMod p)))) :
    F.natDegree = orderOf (ZMod.unitOfCoprime p hp) := by
  let f := ZMod.castHom (dvd_pow_self p hr.ne') (ZMod p)
  have hF : F.map f ∣ cyclotomic m (ZMod p) := by
    simpa only [map_cyclotomic] using Polynomial.map_dvd f hdiv
  rw [← hmon.natDegree_map f]
  simpa only [pow_one] using natDegree_of_dvd_cyclotomic_of_irreducible
    (p := p) (f := 1) (by simp) hp hF hirr

/-- Over a nontrivial commutative ring, if `Φₘ` is a finite product of monic polynomials of
common positive degree `d`, the number of indexed factors is `φ(m) / d`. This degree count
alone does not make the factors independent CRT slots. -/
theorem slotCount_of_factorization {A I : Type*} [CommRing A] [Nontrivial A] [Fintype I]
    {m d : ℕ} (hd : 0 < d) (F : I → A[X]) (hF : cyclotomic m _ = ∏ i, F i)
    (hmon : ∀ i, (F i).Monic) (hdeg : ∀ i, (F i).natDegree = d) :
    Fintype.card I = m.totient / d := by
  apply Nat.eq_div_of_mul_eq_left hd.ne'
  rw [← natDegree_cyclotomic m A, hF, natDegree_prod_of_monic _ _ fun i _ => hmon i]
  simp [hdeg]

private theorem factors_coprime {m p r : ℕ} (hp : m.Coprime p) {I : Type*} [Fintype I]
    (F : I → (ZMod (p ^ r))[X]) (hF : cyclotomic m _ = ∏ i, F i) :
    Pairwise fun i j => IsCoprime (F i) (F j) := by
  classical
  have hu := (ZMod.isUnit_iff_coprime m _).mpr (hp.pow_right r)
  have hs : (X ^ m - 1 : (ZMod (p ^ r))[X]).Separable := by
    simpa using separable_X_pow_sub_C_unit (1 : (ZMod (p ^ r))ˣ) hu
  intro i j hij
  apply Separable.isCoprime
  apply (hs.of_dvd (cyclotomic.dvd_X_pow_sub_one m _)).of_dvd
  rw [hF]
  simpa [hij] using prod_dvd_prod_of_subset ({i, j} : Finset I) univ F (subset_univ _)

/-- The Chinese remainder coordinates of a plaintext: if `m` and `p` are coprime and the
cyclotomic polynomial over `ZMod (p^r)` factors as `∏ i, F i`, reduction modulo its factors
identifies the plaintext ring with the product of their slot rings. Separability gives
pairwise coprimality; it is not an extra hypothesis. -/
@[no_expose] noncomputable def plaintextCRT {m p r : ℕ} (hp : m.Coprime p) {I : Type*} [Fintype I]
    (F : I → (ZMod (p ^ r))[X]) (hF : cyclotomic m _ = ∏ i, F i) :
    PlaintextRing m p r ≃+* ((i : I) → AdjoinRoot (F i)) := by
  let J (i : I) := Ideal.span {F i}
  have hc : Pairwise (Function.onFun IsCoprime J) := fun i j hij =>
    (Ideal.isCoprime_span_singleton_iff _ _).mpr (factors_coprime hp F hF hij)
  refine (Ideal.quotEquivOfEq ?_).trans (Ideal.quotientInfRingEquivPiQuotient J hc)
  change Ideal.span {cyclotomic m _} = ⨅ i, J i
  rw [hF, ← Ideal.prod_span_singleton, Ideal.prod_eq_iInf_of_pairwise_isCoprime (hc.set_pairwise _)]
  simp [J]

/-- On a polynomial representative, CRT reduces the same polynomial modulo each factor. -/
@[simp] theorem plaintextCRT_mk {m p r : ℕ} (hp : m.Coprime p) {I : Type*} [Fintype I]
    (F : I → (ZMod (p ^ r))[X]) (hF : cyclotomic m _ = ∏ i, F i) (f : (ZMod (p ^ r))[X])
    (i : I) : plaintextCRT hp F hF (AdjoinRoot.mk _ f) i = AdjoinRoot.mk (F i) f := by
  unfold plaintextCRT
  rfl

/-- Given HElib's identifications of the factor rings with the first slot ring, the CRT
coordinates of `plaintextCRT` take values in a product of copies of that *one* ring.
The identifications need not be compatible with substitutions; using this encoding for the
good/bad criterion additionally requires the shift rule of `HypercubeCoordinates`. -/
noncomputable def plaintextSlots {m p r : ℕ} (hp : m.Coprime p) {I : Type*} [Fintype I]
    (F : I → (ZMod (p ^ r))[X]) (hF : cyclotomic m _ = ∏ i, F i) (first : I)
    (identify : (i : I) → AdjoinRoot (F i) ≃+* AdjoinRoot (F first)) :
    PlaintextRing m p r ≃+* (I → AdjoinRoot (F first)) :=
  (plaintextCRT hp F hF).trans (RingEquiv.piCongrRight identify)

/-- On a polynomial representative, each slot identifies the residue modulo its factor
with an element of the first slot ring. -/
@[simp] theorem plaintextSlots_mk {m p r : ℕ} (hp : m.Coprime p) {I : Type*} [Fintype I]
    (F : I → (ZMod (p ^ r))[X]) (hF : cyclotomic m _ = ∏ i, F i) (first : I)
    (identify : (i : I) → AdjoinRoot (F i) ≃+* AdjoinRoot (F first)) (f : (ZMod (p ^ r))[X])
    (i : I) : plaintextSlots hp F hF first identify (AdjoinRoot.mk _ f) i =
      identify i (AdjoinRoot.mk (F i) f) := by
  simp [plaintextSlots]

open scoped Fin.NatCast

/-- Shift every slot in a cyclic hypercolumn forward by one. For positive width `D`, the
value at output slot `q` comes from input slot `q - 1` modulo `D`. -/
def slotRotation (E : Type*) [Ring E] (D : ℕ) : (Fin D → E) ≃+* (Fin D → E) :=
  RingEquiv.piCongrLeft' (fun _ => E) (finRotate D)

private theorem slotRotation_apply {E : Type*} [Ring E] {D : ℕ} [NeZero D]
    (v : Fin D → E) (q : Fin D) :
    slotRotation E D v q = v (q - 1) := by
  rw [slotRotation, RingEquiv.piCongrLeft'_apply, finRotate_symm_apply]

/-- After `i` rotations of a positive-length column over `E`, output `q` holds the value
initially at `q - i` modulo `D`. -/
theorem slotRotation_pow_apply {E : Type*} [Ring E] {D : ℕ} [NeZero D] (i : ℕ)
    (v : Fin D → E) (q : Fin D) : (slotRotation E D ^ i) v q = v (q - (i : Fin D)) := by
  induction i generalizing v with
  | zero => simp [RingAut.one_apply]
  | succ i ih =>
    rw [pow_succ, RingAut.mul_apply, ih, slotRotation_apply, Nat.cast_succ, sub_sub]

/-- Given slot coordinates `e` on a ring, rotate in the cyclic dimension of size `D`,
leaving the hypercolumn index `c : C` unchanged. At width zero there are no slots to move. -/
def hypercubeRotation {R E C : Type*} [Ring R] [Ring E] {D : ℕ}
    (e : R ≃+* (C → Fin D → E)) : R ≃+* R :=
  e.trans ((RingEquiv.piCongrRight fun _ : C => slotRotation E D).trans e.symm)

/-- In the coordinates `e`, the `i`-th power of the transported rotation reads slot `q-i`
of the same hypercolumn. Thus the formula does not require a good dimension. -/
theorem hypercubeRotation_pow_apply {R E C : Type*} [Ring R] [Ring E] {D : ℕ} [NeZero D]
    (e : R ≃+* (C → Fin D → E)) (i : ℕ) (v : R) (c : C) (q : Fin D) :
    e ((hypercubeRotation e ^ i) v) c q = e v c (q - (i : Fin D)) := by
  induction i generalizing v with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, RingAut.mul_apply, ih]
    simp only [hypercubeRotation, RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
    rw [RingEquiv.piCongrRight_apply, slotRotation_apply, Nat.cast_succ, sub_sub]

/-- In any such system of cyclic slot coordinates, `D` rotations are the identity
on the plaintext ring, even if the underlying substitution has larger order. -/
theorem hypercubeRotation_pow_dim {R E C : Type*} [Ring R] [Ring E] {D : ℕ} [NeZero D]
    (e : R ≃+* (C → Fin D → E)) : hypercubeRotation e ^ D = 1 := by
  apply RingEquiv.ext fun v => e.injective (funext fun c => funext fun q => ?_)
  rw [hypercubeRotation_pow_apply, Fin.natCast_self, sub_zero, RingAut.one_apply]

/-- A columnwise `E`-linear operator in slot coordinates has a diagonal representation
(Equation (5)). Each hypercolumn may have its own linear operator. -/
theorem exists_diagonals_of_columnwise {R E C : Type*} [Ring R] [CommRing E] {D : ℕ} [NeZero D]
    (e : R ≃+* (C → Fin D → E)) (T : C → (Fin D → E) →ₗ[E] (Fin D → E)) :
    ∃ κ : ℕ → R, ∀ v c, e (linearMap1D (hypercubeRotation e) D κ v) c = T c (e v c) := by
  let coeff (i : ℕ) (c : C) (q : Fin D) := T c (Pi.single (q - (i : Fin D)) 1) q
  refine ⟨fun i => e.symm (coeff i), fun v c => funext fun q => ?_⟩
  let readout := (Pi.evalRingHom (fun _ : Fin D => E) q).comp
    ((Pi.evalRingHom (fun _ : C => Fin D → E) c).comp e.toRingHom)
  change readout (∑ i ∈ range D, _ * _) = _
  rw [map_sum, ← Fin.sum_univ_eq_sum_range]
  simp only [readout, RingHom.comp_apply, Pi.evalRingHom_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, map_mul, RingEquiv.apply_symm_apply, hypercubeRotation_pow_apply,
    coeff, Fin.cast_val_eq_self]
  let x := e v c
  calc
    _ = ∑ j : Fin D, (T c (Pi.single j 1) q) * x j :=
      Fintype.sum_equiv (Equiv.subLeft q) _ _ fun _ => rfl
    _ = T c (∑ j, Pi.single j (x j)) q := by
      rw [map_sum]
      change _ = Pi.evalRingHom (fun _ : Fin D => E) q (∑ j, T c (Pi.single j (x j)))
      rw [map_sum]
      apply sum_congr rfl
      intro j _
      have hs : Pi.single j (x j) = x j • (Pi.single j 1 : Fin D → E) := by
        simpa using (Pi.single_smul (f := fun _ : Fin D => E) j (x j) (1 : E))
      rw [hs, map_smul]
      exact mul_comm _ _
    _ = _ := by rw [univ_sum_single]

/-- The order of `u` modulo any subgroup `previous`. In a hypercube basis, `previous` is the
subgroup generated by the Frobenius unit and the preceding basis generators. -/
noncomputable def dimensionSize {m : ℕ} (previous : Subgroup (ZMod m)ˣ) (u : (ZMod m)ˣ) : ℕ :=
  orderOf (QuotientGroup.mk' previous u)

/-- The order of `u` modulo `previous` divides its full order. -/
theorem dimensionSize_dvd_orderOf {m : ℕ} (previous : Subgroup (ZMod m)ˣ) (u : (ZMod m)ˣ) :
    dimensionSize previous u ∣ orderOf u := orderOf_map_dvd _ _

/-- Coordinates for one dimension of a hypercube. At position `q` of column `c`, the
coordinate homomorphism is its position-zero readout after substitution by `u^(-q)`.
This convention moves data forward under the positive logical rotation. The coordinates
are supplied by the plaintext slot encoding, not assumed to identify a rotation with a
single substitution at the wraparound. -/
structure HypercubeCoordinates {G R E : Type*} [Group G] [Ring R] [Ring E]
    (θ : G →* (R ≃+* R)) (u : G) (C : Type*) (D : ℕ) [NeZero D] where
  /-- Ring equivalence from plaintexts to their indexed slots. -/
  slots : R ≃+* (C → Fin D → E)
  /-- Relative to position zero, slot `q` is read after substitution by `u^(-q)`. -/
  read_slot (x : R) (c : C) (q : Fin D) :
    slots x c q = slots (θ (u ^ (-(q.val : ℤ))) x) c 0

private theorem crt_bijective {R E I : Type*} [CommRing R] [CommRing E] [Finite I]
    (f : I → R →+* E) (onto : ∀ i, Function.Surjective (f i))
    (separate : (⨅ i, RingHom.ker (f i)) = ⊥)
    (cop : Pairwise fun i j => IsCoprime (RingHom.ker (f i)) (RingHom.ker (f j))) :
    Function.Bijective (RingHom.pi f) := by
  constructor
  · apply (RingHom.injective_iff_ker_eq_bot _).mpr
    apply (RingHom.ker_eq_bot_iff_eq_zero _).mpr
    intro x hx
    have hmem : x ∈ ⨅ i, RingHom.ker (f i) :=
      (Submodule.mem_iInf _).mpr fun i => RingHom.mem_ker.mpr (congrFun hx i)
    rwa [separate, Submodule.mem_bot] at hmem
  · intro v
    choose y hy using fun i => onto i (v i)
    obtain ⟨x, hx⟩ := Ideal.pi_quotient_surjective cop (fun i =>
      Ideal.Quotient.mk (RingHom.ker (f i)) (y i))
    refine ⟨x, funext fun i => ?_⟩
    exact (congrArg (f i).kerLift (hx i)).trans (hy i)

/-- For a finite column-index type `C` and positive dimension `D`, construct compatible
`HypercubeCoordinates` from surjective position-zero readouts. Their translates by the
given action of `u^(-q)` must have pairwise comaximal kernels with zero intersection.
CRT then makes the simultaneous readout a ring equivalence with the required shift rule. -/
@[no_expose] noncomputable def hypercubeCoordinatesOfCRT {G R E C : Type*} [Group G]
    [CommRing R] [CommRing E]
    [Finite C] (θ : G →* (R ≃+* R)) (u : G) (D : ℕ) [NeZero D] (base : C → R →+* E)
    (onto : ∀ c, Function.Surjective (base c))
    (separate : (⨅ k : C × Fin D, RingHom.ker ((base k.1).comp
      (θ (u ^ (-(k.2.val : ℤ)))).toRingHom)) = ⊥)
    (cop : Pairwise fun k l : C × Fin D => IsCoprime
      (RingHom.ker ((base k.1).comp (θ (u ^ (-(k.2.val : ℤ)))).toRingHom))
      (RingHom.ker ((base l.1).comp (θ (u ^ (-(l.2.val : ℤ)))).toRingHom))) :
    HypercubeCoordinates (E := E) θ u C D := by
  let f (k : C × Fin D) := (base k.1).comp (θ (u ^ (-(k.2.val : ℤ)))).toRingHom
  let allSlots := RingHom.pi fun c => RingHom.pi fun q => f (c, q)
  have hbij := crt_bijective f (fun k => (onto k.1).comp (θ _).surjective) separate cop
  refine ⟨RingEquiv.ofBijective allSlots ⟨?_, ?_⟩, ?_⟩
  · intro x y h
    exact hbij.injective (funext fun k => congrFun (congrFun h k.1) k.2)
  · intro v
    obtain ⟨x, hx⟩ := hbij.surjective (Function.uncurry v)
    exact ⟨x, funext fun c => funext fun q => congrFun hx (c, q)⟩
  · intro x c q
    change base c _ = base c (θ (u ^ (-((0 : Fin D).val : ℤ))) _)
    simp

/-- In coordinates constructed by CRT, slot `q` applies the base readout of its column
after substitution by `u^(-q)`. -/
@[simp] theorem hypercubeCoordinatesOfCRT_slots_apply {G R E C : Type*} [Group G]
    [CommRing R] [CommRing E] [Finite C] (θ : G →* (R ≃+* R)) (u : G) (D : ℕ) [NeZero D]
    (base : C → R →+* E) (onto : ∀ c, Function.Surjective (base c)) (separate : _) (cop : _)
    (x : R) (c : C) (q : Fin D) :
    (hypercubeCoordinatesOfCRT θ u D base onto separate cop).slots x c q =
      base c (θ (u ^ (-(q.val : ℤ))) x) := by
  unfold hypercubeCoordinatesOfCRT
  rfl

private theorem read_substitution {G R E C : Type*} [Group G] [Ring R] [Ring E]
    {θ : G →* (R ≃+* R)} {u : G} {D : ℕ} [NeZero D] (a : HypercubeCoordinates (E := E) θ u C D)
    (n : ℤ) (v : R) (c : C) (q : Fin D) :
    a.slots (θ (u ^ n) v) c q = a.slots (θ (u ^ (-(q.val : ℤ) + n)) v) c 0 := by
  rw [a.read_slot _ c q, zpow_add, map_mul, RingAut.mul_apply]

private theorem wrapped_index {D : ℕ} (q i : Fin D) :
    ((q - i).val : ℤ) = if i ≤ q then (q.val : ℤ) - i.val else (q.val : ℤ) - i.val + D := by
  split_ifs with h
  · rw [Fin.sub_val_of_le h, Int.natCast_sub h]
  · have hlt : q.val < i.val := lt_of_not_ge h
    rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]
    omega

/-- The zero-one output mask for a rotation by `i < D` keeps exactly the slots whose
coordinate is at least `i`. It selects the part which did not wrap around. -/
def rotationMask {R E C : Type*} [Ring R] [Ring E] {D : ℕ} (e : R ≃+* (C → Fin D → E))
    (i : Fin D) : R := e.symm (fun _ q => if i ≤ q then 1 else 0)

/-- In any hypercube coordinates, rotation by `i < D` uses substitution by `u^i` off the
wrap and by `u^(i-D)` on the wrap (Equation (3)). The mask and its complement are plaintexts. -/
theorem rotation_eq_masked {G R E C : Type*} [Group G] [Ring R] [Ring E]
    {θ : G →* (R ≃+* R)} {u : G} {D : ℕ} [NeZero D] (a : HypercubeCoordinates (E := E) θ u C D)
    (i : Fin D) (v : R) :
    (hypercubeRotation a.slots ^ i.val) v = rotationMask a.slots i * θ (u ^ i.val) v +
      (1 - rotationMask a.slots i) * θ (u ^ ((i.val : ℤ) - D)) v := by
  apply a.slots.injective (funext fun c => funext fun q => ?_)
  rw [hypercubeRotation_pow_apply, Fin.cast_val_eq_self, a.read_slot v c (q - i)]
  simp only [map_add, map_mul, map_sub, map_one, Pi.add_apply, Pi.mul_apply, Pi.sub_apply,
    Pi.one_apply, rotationMask, RingEquiv.apply_symm_apply, ← zpow_natCast u i.val]
  rw [read_substitution a (i.val : ℤ) v c q, read_substitution a ((i.val : ℤ) - D) v c q,
    wrapped_index]
  split_ifs <;> simp only [one_mul, sub_self, zero_mul, add_zero, sub_zero, zero_add]
    <;> apply congrArg (fun n : ℤ => a.slots (θ (u ^ n) v) c 0) <;> omega

private theorem pull_mask {R : Type*} [CommRing R] (ρ α : R ≃+* R) {m : R}
    (hm : IsIdempotentElem m) (h : ∀ x, m * ρ x = m * α x) : ρ.symm m = α.symm m := by
  have pull (e f : R ≃+* R) (he : ∀ x, m * e x = m * f x) :
      e.symm m * f.symm m = e.symm m := by
    apply e.injective
    rw [map_mul, e.apply_symm_apply, he, f.apply_symm_apply, hm.eq]
  exact (pull ρ α h).symm.trans ((mul_comm _ _).trans (pull α ρ fun x => (h x).symm))

/-- Equivalently one may mask *before* substituting (Equation (2)). For `i < D`, pull the
output mask back by `i` logical rotations: apply `u^i` to the selected input slots and
`u^(i-D)` to the complementary slots. The slot and plaintext rings here are commutative. -/
theorem rotation_eq_input_masked {G R E C : Type*} [Group G] [CommRing R] [CommRing E]
    {θ : G →* (R ≃+* R)} {u : G} {D : ℕ} [NeZero D]
    (a : HypercubeCoordinates (E := E) θ u C D) (i : Fin D) (v : R) :
    let ρ := hypercubeRotation a.slots ^ i.val
    let μ := ρ.symm (rotationMask a.slots i)
    ρ v = θ (u ^ i.val) (μ * v) + θ (u ^ ((i.val : ℤ) - D)) ((1 - μ) * v) := by
  let m := rotationMask a.slots i
  let ρ := hypercubeRotation a.slots ^ i.val
  let α := θ (u ^ i.val)
  let β := θ (u ^ ((i.val : ℤ) - D))
  change ρ v = α (ρ.symm m * v) + β ((1 - ρ.symm m) * v)
  have hm : IsIdempotentElem m := by
    apply a.slots.injective (funext fun c => funext fun q => ?_)
    simp only [map_mul, m, rotationMask, RingEquiv.apply_symm_apply, Pi.mul_apply]
    split_ifs <;> simp
  have out (x : R) : ρ x = m * α x + (1 - m) * β x := rotation_eq_masked a i x
  have hα := pull_mask ρ α hm (fun x => by
    rw [out, mul_add, ← mul_assoc, hm.eq, ← mul_assoc, hm.mul_one_sub_self, zero_mul, add_zero])
  have hβ := pull_mask ρ β hm.one_sub (fun x => by
    rw [out, mul_add, ← mul_assoc, hm.one_sub_mul_self, zero_mul, zero_add, ← mul_assoc,
      hm.one_sub.eq])
  have hc : 1 - ρ.symm m = β.symm (1 - m) := (by rw [map_sub, map_one] :
    1 - ρ.symm m = ρ.symm (1 - m)).trans hβ
  rw [out, map_mul, map_mul, hc, hα, α.apply_symm_apply, β.apply_symm_apply]

/-- If `u^D = 1` (in particular if `u` has order `D`), one substitution suffices:
rotation by `i < D` is exactly substitution by `u^i` (Equation (1)). -/
theorem rotation_eq_substitution_of_good {G R E C : Type*} [Group G] [Ring R] [Ring E]
    {θ : G →* (R ≃+* R)} {u : G} {D : ℕ} [NeZero D] (a : HypercubeCoordinates (E := E) θ u C D)
    (good : u ^ D = 1) (i : Fin D) : hypercubeRotation a.slots ^ i.val = θ (u ^ i.val) := by
  apply RingEquiv.ext fun v => ?_
  rw [rotation_eq_masked a, zpow_sub, zpow_natCast, zpow_natCast, good, inv_one, mul_one,
    ← add_mul, add_sub_cancel, one_mul]

private theorem read_root_injective {A E : Type*} [CommRing A] [CommRing E] [Nontrivial E]
    {m : ℕ} [NeZero m] (hm : IsUnit (m : A)) (read : AdjoinRoot (cyclotomic m A) →+* E) :
    Function.Injective (fun t : (ZMod m)ˣ => read (AdjoinRoot.root _ ^ (t : ZMod m).val)) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal E
  let K := E ⧸ M
  let φ := (Ideal.Quotient.mk M).comp read
  let c := φ.comp (AdjoinRoot.of (cyclotomic m A))
  let ζ := φ (AdjoinRoot.root (cyclotomic m A))
  let : Field K := Ideal.Quotient.field M
  have : NeZero (m : K) := ⟨(show IsUnit (m : K) by simpa using hm.map c).ne_zero⟩
  have hz : IsPrimitiveRoot ζ m := by
    apply isRoot_cyclotomic_iff.mp
    rw [IsRoot.def, ← map_cyclotomic m c, eval_map]
    exact (hom_eval₂ _ _ φ _).symm.trans (by rw [AdjoinRoot.eval₂_root, map_zero])
  intro s t h
  apply Units.ext
  apply ZMod.val_injective
  apply hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  exact (map_pow φ _ _).symm.trans ((congrArg (Ideal.Quotient.mk M) h).trans (map_pow φ _ _))

/-- For hypercube coordinates compatible with the Galois action (slot `q` is read at position
zero after substitution by `u^(-q)`), the one-step rotation in a bad dimension is not any single
substitution. Here `1 < D < orderOf u`, there is a column of nontrivial slots, and `m` is a unit
in the coefficient ring (as when `A = ZMod (p^r)` and `p` is coprime to `m`). A singleton
dimension, in contrast, has the identity rotation. -/
theorem rotation_ne_substitution_of_bad {A E C : Type*} [CommRing A] [CommRing E] [Nontrivial E]
    {m D : ℕ} [NeZero D] (hm : 1 < m) (hunit : IsUnit (m : A)) (u : (ZMod m)ˣ)
    (a : HypercubeCoordinates (E := E) (cyclotomicSubstitution A hm) u C D) (c : C)
    (hd : 1 < D) (hbad : D < orderOf u) (t : (ZMod m)ˣ) :
    hypercubeRotation a.slots ≠ cyclotomicSubstitution A hm t := by
  have : NeZero m := ⟨by omega⟩
  let θ := cyclotomicSubstitution A hm
  let x := AdjoinRoot.root (cyclotomic m A)
  let i : Fin D := ⟨1, hd⟩
  let read (q : Fin D) := (Pi.evalRingHom (fun _ : Fin D => E) q).comp
    ((Pi.evalRingHom (fun _ : C => Fin D → E) c).comp a.slots.toRingHom)
  have sep (q : Fin D) : Function.Injective (fun s => read q (θ s x)) := by
    change Function.Injective (fun s => read q (substHom hm s x))
    simpa only [x, substHom_root] using read_root_injective hunit (read q)
  intro h
  have eqAt (q : Fin D) := congrArg (fun y => read q y) (rotation_eq_masked a i x)
  have eqMask (q : Fin D) : read q (θ t x) =
      (if i ≤ q then read q (θ u x) else read q (θ (u ^ ((1 : ℤ) - D)) x)) := by
    have hh := eqAt q
    change read q ((hypercubeRotation a.slots ^ 1) x) = _ at hh
    rw [pow_one, h] at hh
    simp only [map_add, map_mul, map_sub, map_one] at hh
    have hmask : read q (rotationMask a.slots i) = if i ≤ q then 1 else 0 := by
      change a.slots (a.slots.symm _) c q = _
      rw [RingEquiv.apply_symm_apply]
    rw [hmask] at hh
    split_ifs at hh ⊢ <;> simpa [i, θ] using hh
  have h₁ : t = u := sep i (by simpa using eqMask i)
  have h₀ : t = u ^ ((1 : ℤ) - D) := sep 0 (by
    have hi : ¬ i ≤ (0 : Fin D) := by change ¬ 1 ≤ 0; decide
    simpa [hi] using eqMask 0)
  have he : u * (u ^ D)⁻¹ = u * 1 := by
    simpa only [zpow_sub, zpow_one, zpow_natCast, mul_one] using h₀.symm.trans h₁
  exact pow_ne_one_of_lt_orderOf (by omega) hbad (inv_eq_one.mp (mul_left_cancel he))

/-- For a nonsingleton HElib dimension of the specified quotient order `D`, rotation by one
is a single polynomial substitution if and only if the generator already has order `D`
before quotienting. The coefficient characteristic need not be prime: `p` coprime to `m`
makes `m` a unit modulo `p^r`. This assumes nontrivial slots, a column, and compatible
`HypercubeCoordinates` for the Galois action: slot `q` is read after substitution by `u^(-q)`.
For finite columns the CRT constructor derives this from surjective translated readouts
with pairwise comaximal kernels and zero intersection, not from the quotient order alone. -/
theorem plaintext_single_substitution_iff_good {m p r D : ℕ} [NeZero D] {E C : Type*}
    [CommRing E] [Nontrivial E] (hm : 1 < m) (hp : m.Coprime p) (previous : Subgroup (ZMod m)ˣ)
    (u : (ZMod m)ˣ) (size : D = dimensionSize previous u) (hd : 1 < D)
    (a : HypercubeCoordinates (E := E) (cyclotomicSubstitution (ZMod (p ^ r)) hm) u C D) (c : C) :
    (∃ t, hypercubeRotation a.slots = cyclotomicSubstitution (ZMod (p ^ r)) hm t) ↔
      orderOf u = D := by
  have : NeZero m := ⟨by omega⟩
  constructor
  · rintro ⟨t, ht⟩
    have hdvd : D ∣ orderOf u := size ▸ dimensionSize_dvd_orderOf previous u
    have hle := Nat.le_of_dvd (orderOf_pos u) hdvd
    by_contra h
    exact rotation_ne_substitution_of_bad hm ((ZMod.isUnit_iff_coprime m _).mpr (hp.pow_right r))
      u a c hd (by omega) t ht
  · intro hg
    refine ⟨u, ?_⟩
    have hpow : u ^ D = 1 := hg ▸ pow_orderOf_eq_one u
    simpa only [pow_one] using rotation_eq_substitution_of_good a hpow (⟨1, hd⟩ : Fin D)

/-- For the HElib plaintext quotient with CRT coordinates in a hypercube of positive
width `D`, the square-root BSGS schedule evaluates *any* columnwise `E`-linear transformation.
No good-dimension hypothesis or ciphertext implementation is needed. -/
theorem plaintext_bsgs_columnwise {m p r D : ℕ} [NeZero D] {E C : Type*} [CommRing E]
    (e : PlaintextRing m p r ≃+* (C → Fin D → E)) (T : C → (Fin D → E) →ₗ[E] (Fin D → E)) :
    ∃ κ : ℕ → PlaintextRing m p r, ∀ v c,
      e (bsgsLinearMap (hypercubeRotation e) D (bsgsBabySteps D)
        (bsgsGiantSteps D (bsgsBabySteps D)) κ v) c = T c (e v c) := by
  obtain ⟨κ, hκ⟩ := exists_diagonals_of_columnwise e T
  exact ⟨κ, fun v c => by rw [bsgsLinearMap_sqrt_eq_linearMap1D, hκ]⟩

end Cslib.Crypto.PPML.BabyStepGiantStepLinearMap
