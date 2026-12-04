/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Coefficient decompositions in ML-DSA

The scalar operations return an integer pair (high part, low part). `power2Round` uses the radix
$2^d$, including $d = 0$. `decompose` uses a positive radix $\alpha$ and replaces a tentative
multiple $q - 1$ by zero, subtracting one from the tentative low part. HighBits and LowBits are its
first and second projections. Both start with the least nonnegative representative modulo $q$
and choose the positive half-radix on a tie.

The formulas are defined for all nonzero $q$ (and nonzero $\alpha$ for Decompose). The high-part
range and signed low-part bound for Decompose require $\alpha$ to be even, to divide $q - 1$, and
to satisfy $2\alpha < q$; primality of $q$ is not needed. The polynomial lifts act on the canonical
remainders in $\mathbb{Z}_q[X]/(X^{256}+1)$. Outputs are given as integer coefficient tables, with
high and low parts paired at each coefficient. The vector lifts apply the polynomial lifts to each
entry of a vector of any natural length.

## References

* National Institute of Standards and Technology, *Module-Lattice-Based Digital Signature
  Standard*, FIPS 204 (2024), https://doi.org/10.6028/NIST.FIPS.204, §2.3 (centered residues)
  and §7.4, pp. 39–41 (Algorithms 35–38 and the coefficientwise convention).
* Léo Ducas, Eike Kiltz, Tancrède Lepoint, Vadim Lyubashevsky, Peter Schwabe, Gregor Seiler,
  and Damien Stehlé, *CRYSTALS-Dilithium: A Lattice-Based Digital Signature Scheme*,
  IACR Transactions on Cryptographic Hardware and Embedded Systems, 2018(1), 238–268,
  https://doi.org/10.13154/tches.v2018.i1.238-268, §2.4, pp. 244–245 (the scalar decompositions).
* `CSLibExt.Crypto.PublicKey.MLKEM.Compression.compressPolynomial` is the precedent for using
  `AdjoinRoot.modByMonicHom` to read canonical coefficients; its scalar rounding is different.
-/

public section

namespace Cslib.Crypto.Signatures.MLDSA

private def radixRound (a : ℕ) (x : ℕ) : ℤ × ℤ :=
  let low := (x : ZMod a).valMinAbs
  ((x - low) / a, low)

private lemma radixRound_spec (a x : ℕ) [NeZero a] :
    (x : ℤ) = (radixRound a x).1 * a + (radixRound a x).2 ∧
      (radixRound a x).2 * 2 ∈ Set.Ioc (-(a : ℤ)) a := by
  let low := (x : ZMod a).valMinAbs
  have hdvd : (a : ℤ) ∣ (x : ℤ) - low := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, ZMod.coe_valMinAbs,
      sub_self]
  exact ⟨by dsimp [radixRound]; rw [Int.ediv_mul_cancel_of_dvd hdvd, sub_add_cancel],
    ZMod.valMinAbs_mem_Ioc _⟩

private lemma radixRound_eq_of_parts {a x : ℕ} [NeZero a] {hi lo : ℤ}
    (hx : (x : ℤ) = hi * a + lo) (hlo : lo * 2 ∈ Set.Ioc (-(a : ℤ)) a) :
    radixRound a x = (hi, lo) := by
  have hcast : (x : ZMod a) = (lo : ZMod a) := by
    simpa using congrArg (fun z : ℤ ↦ (z : ZMod a)) hx
  have hlow := (ZMod.valMinAbs_spec _ _).2 ⟨hcast, hlo⟩
  have hdiv : ((x : ℤ) - lo) / a = hi := by
    rw [show (x : ℤ) - lo = hi * a by omega, Int.mul_ediv_cancel _ (by exact_mod_cast NeZero.ne a)]
  simp only [radixRound, hlow, hdiv]

/-- **ML-DSA Power2Round.** For nonzero $q$, width $d : \mathbb{N}$ and $r\in\mathbb{Z}_q$,
let $r^+$ be the least nonnegative representative and take the low part to be its centered residue
modulo $2^d$, in $(-2^d/2,2^d/2]$. The high part is the exact quotient of $r^+$ minus that low part
by $2^d$. The pair is returned high part first. At width zero this gives $(r^+,0)$.
See FIPS 204, §7.4, Algorithm 35. -/
def power2Round {q : ℕ} [NeZero q] (d : ℕ) (r : ZMod q) : ℤ × ℤ :=
  radixRound (2 ^ d) r.val

/-- **Exact characterization of Power2Round.** For nonzero $q$ and natural width $d$, the
output is $(h,l)$ exactly when $r^+=h2^d+l$ and $-2^d<2l\le 2^d$, where $r^+$ is the least
nonnegative representative. The positive endpoint is included, not the negative one. -/
lemma power2Round_eq_iff {q : ℕ} [NeZero q] {d : ℕ} {r : ZMod q} {hi lo : ℤ} :
    power2Round d r = (hi, lo) ↔
      (r.val : ℤ) = hi * (2 ^ d : ℤ) + lo ∧ lo * 2 ∈ Set.Ioc (-(2 ^ d : ℤ)) (2 ^ d) := by
  constructor
  · intro h
    change radixRound (2 ^ d) r.val = _ at h
    have hs := radixRound_spec (2 ^ d) r.val
    rw [h] at hs
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hs
  · rintro ⟨hx, hlo⟩
    exact radixRound_eq_of_parts (a := 2 ^ d) (x := r.val)
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hx)
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hlo)

/-- **ML-DSA Decompose, HighBits and LowBits.** For nonzero $q$ and positive radix $\alpha$,
let $r^+$ be the least nonnegative representative of $r\in\mathbb{Z}_q$. Take $l$ to be the
centered residue of $r^+$ modulo $\alpha$, in $(-\alpha/2,\alpha/2]$, with positive ties. When
$r^+-l=q-1$ return $(0,l-1)$; otherwise return $((r^+-l)/\alpha,l)$, with exact division.
HighBits is the first projection and LowBits the second. FIPS 204, §7.4, Algorithms 36–38,
uses $\alpha=2\gamma_2$ dividing $q-1$. -/
def decompose {q : ℕ} [NeZero q] (α : ℕ) [NeZero α] (r : ZMod q) : ℤ × ℤ :=
  let parts := radixRound α r.val
  if (r.val : ℤ) - parts.2 = (q : ℤ) - 1 then (0, parts.2 - 1) else parts

/-- **Decompose from the preliminary integer rounding.** For nonzero $q$ and positive
$\alpha$, suppose $r^+=h\alpha+l$ with $-\alpha<2l\le\alpha$, where $r^+$ is the least
nonnegative representative. Decompose returns $(0,l-1)$ if $h\alpha=q-1$, and $(h,l)$ otherwise. -/
lemma decompose_eq_of_parts {q α : ℕ} [NeZero q] [NeZero α] {r : ZMod q} {hi lo : ℤ}
    (hx : (r.val : ℤ) = hi * α + lo) (hlo : lo * 2 ∈ Set.Ioc (-(α : ℤ)) α) :
    decompose α r = if hi * α = (q : ℤ) - 1 then (0, lo - 1) else (hi, lo) := by
  rw [decompose, radixRound_eq_of_parts hx hlo]
  simp only [show (r.val : ℤ) - lo = hi * α by omega]

/-- **Bounds and modular reconstruction for Decompose.** For nonzero $q$ and positive even
$\alpha$ dividing $q-1$ with $2\alpha<q$, the output $(h,l)$ has $0\le h<(q-1)/\alpha$ and
$-\alpha\le 2l\le\alpha$, and $h\alpha+l$ reduces to $r$ modulo $q$. The low bound is closed
because the wraparound can give $l=-\alpha/2$. Oddness and primality are not assumed separately. -/
lemma decompose_spec {q α : ℕ} [NeZero q] [NeZero α] (heven : Even α) (hdvd : α ∣ q - 1)
    (hsize : 2 * α < q) (r : ZMod q) :
    let b := decompose α r
    (0 ≤ b.1 ∧ b.1 < ((q : ℤ) - 1) / α) ∧
      (- (α : ℤ) ≤ b.2 * 2 ∧ b.2 * 2 ≤ α) ∧ ((b.1 * α + b.2 : ℤ) : ZMod q) = r := by
  have ⟨hx, hlo⟩ := radixRound_spec α r.val
  generalize radixRound α r.val = bits at hx hlo
  obtain ⟨hi, lo⟩ := bits
  dsimp only at hx hlo
  obtain ⟨hl, hu⟩ := hlo
  have hnonneg : (0 : ℤ) ≤ r.val := Int.natCast_nonneg _
  have hval : (r.val : ℤ) < q := by exact_mod_cast r.val_lt
  have ha : (0 : ℤ) < α := by exact_mod_cast NeZero.pos α
  have hq : 1 ≤ q := by omega
  have hdiv : (α : ℤ) ∣ (q : ℤ) - 1 := by exact_mod_cast hdvd
  let m : ℤ := ((q : ℤ) - 1) / α
  have hm : m * α = (q : ℤ) - 1 := Int.ediv_mul_cancel_of_dvd hdiv
  have hm2 : 2 ≤ m := (Int.le_ediv_iff_mul_le ha).2 (by omega)
  have hhi : 0 ≤ hi := by
    by_contra! hn
    have := mul_le_mul_of_nonneg_right (show hi ≤ -1 by omega) ha.le
    simp only [neg_mul, one_mul] at this
    omega
  have hhim : hi ≤ m := by
    by_contra! hn
    have := mul_le_mul_of_nonneg_right (show m + 1 ≤ hi by omega) ha.le
    rw [add_mul, one_mul, hm] at this
    omega
  have hr : ((r.val : ℤ) : ZMod q) = r := by simp
  dsimp only
  rw [decompose_eq_of_parts hx ⟨hl, hu⟩]
  split_ifs with hw
  · have hshift : (r.val : ℤ) = q + (lo - 1) := by omega
    have hlo' : lo ≤ 0 := by omega
    obtain ⟨g, hg⟩ := heven
    have hα : (α : ℤ) = (g : ℤ) + g := by exact_mod_cast hg
    exact ⟨⟨le_rfl, by omega⟩, ⟨by omega, by omega⟩, by
      simpa [hshift] using hr⟩
  · have hlt : hi < m := by
      refine hhim.lt_of_ne ?_
      rintro rfl
      exact hw hm
    exact ⟨⟨hhi, hlt⟩, ⟨hl.le, hu⟩, by rwa [← hx]⟩

open Polynomial

private noncomputable def canonicalCoeff {q : ℕ}
    (p : AdjoinRoot (X ^ 256 + 1 : (ZMod q)[X])) (j : Fin 256) : ZMod q :=
  (AdjoinRoot.modByMonicHom (by
    rw [← C_1]
    exact monic_X_pow_add_C (n := 256) (1 : ZMod q) (by decide)) p).coeff j

/-- **Power2Round on polynomial classes.** For nonzero $q$ and natural width $d$, apply
Power2Round to each of the 256 coefficients of the canonical remainder modulo $X^{256}+1$.
Each coefficient gives an integer pair, high part first. See FIPS 204, §7.4, p. 39 and
Algorithm 35. -/
noncomputable def power2RoundCoeffs {q : ℕ} [NeZero q] (d : ℕ)
    (p : AdjoinRoot (X ^ 256 + 1 : (ZMod q)[X])) : Fin 256 → ℤ × ℤ :=
  fun j ↦ power2Round d (canonicalCoeff p j)

/-- **Decompose on polynomial classes.** For nonzero $q$ and positive $\alpha$, apply
Decompose (including its wraparound) to each of the 256 coefficients of the canonical remainder
modulo $X^{256}+1$. Projecting the first or second entry at each coefficient gives HighBits or
LowBits, respectively. See FIPS 204, §7.4, p. 39 and Algorithms 36–38. -/
noncomputable def decomposeCoeffs {q : ℕ} [NeZero q] (α : ℕ) [NeZero α]
    (p : AdjoinRoot (X ^ 256 + 1 : (ZMod q)[X])) : Fin 256 → ℤ × ℤ :=
  fun j ↦ decompose α (canonicalCoeff p j)

/-- **Power2Round on vectors of polynomial classes.** For nonzero $q$ and natural width $d$,
apply Power2Round on polynomial classes modulo $X^{256}+1$ to each entry of a vector of length $k$.
The result is indexed by vector entry and then by coefficient. See FIPS 204, §7.4, p. 39. -/
noncomputable def power2RoundVector {q k : ℕ} [NeZero q] (d : ℕ)
    (v : Fin k → AdjoinRoot (X ^ 256 + 1 : (ZMod q)[X])) : Fin k → Fin 256 → ℤ × ℤ :=
  power2RoundCoeffs d ∘ v

/-- **Decompose on vectors of polynomial classes.** For nonzero $q$ and positive $\alpha$,
apply Decompose on polynomial classes modulo $X^{256}+1$ to each entry of a vector of length $k$.
The result is indexed by vector entry and then by coefficient; projecting each pair gives HighBits
or LowBits. See FIPS 204, §7.4, p. 39. -/
noncomputable def decomposeVector {q k : ℕ} [NeZero q] (α : ℕ) [NeZero α]
    (v : Fin k → AdjoinRoot (X ^ 256 + 1 : (ZMod q)[X])) : Fin k → Fin 256 → ℤ × ℤ :=
  decomposeCoeffs α ∘ v

/-- **Power2Round from a polynomial representative.** For nonzero $q$ and natural width $d$,
the result at index $j<256$ is the scalar Power2Round of coefficient $j$ of the remainder of any
representative $p$ modulo $X^{256}+1$, even when $p$ has degree at least 256. -/
lemma power2RoundCoeffs_mk_apply {q : ℕ} [NeZero q] (d : ℕ) (p : (ZMod q)[X]) (j : Fin 256) :
    power2RoundCoeffs d (AdjoinRoot.mk _ p) j = power2Round d ((p %ₘ (X ^ 256 + 1)).coeff j) := by
  unfold power2RoundCoeffs canonicalCoeff
  rw [AdjoinRoot.modByMonicHom_mk]

/-- **Decompose from a polynomial representative.** For nonzero $q$ and positive $\alpha$,
the result at index $j<256$ is the scalar Decompose of coefficient $j$ of the remainder of any
representative $p$ modulo $X^{256}+1$, even when $p$ has degree at least 256. -/
lemma decomposeCoeffs_mk_apply {q : ℕ} [NeZero q] (α : ℕ) [NeZero α]
    (p : (ZMod q)[X]) (j : Fin 256) :
    decomposeCoeffs α (AdjoinRoot.mk _ p) j = decompose α ((p %ₘ (X ^ 256 + 1)).coeff j) := by
  unfold decomposeCoeffs canonicalCoeff
  rw [AdjoinRoot.modByMonicHom_mk]

/-- **Power2Round from vector representatives.** For nonzero $q$, natural width $d$, and a
length-$k$ vector of polynomial representatives, at entry $i<k$ and coefficient $j<256$ the
result is scalar Power2Round on coefficient $j$ of the remainder of representative $i$ modulo
$X^{256}+1$. -/
lemma power2RoundVector_mk_apply {q k : ℕ} [NeZero q] (d : ℕ) (v : Fin k → (ZMod q)[X])
    (i : Fin k) (j : Fin 256) :
    power2RoundVector d (fun t ↦ AdjoinRoot.mk _ (v t)) i j =
      power2Round d (((v i) %ₘ (X ^ 256 + 1)).coeff j) :=
  power2RoundCoeffs_mk_apply d (v i) j

/-- **Decompose from vector representatives.** For nonzero $q$, positive $\alpha$, and a
length-$k$ vector of polynomial representatives, at entry $i<k$ and coefficient $j<256$ the
result is scalar Decompose on coefficient $j$ of the remainder of representative $i$ modulo
$X^{256}+1$. -/
lemma decomposeVector_mk_apply {q k : ℕ} [NeZero q] (α : ℕ) [NeZero α]
    (v : Fin k → (ZMod q)[X]) (i : Fin k) (j : Fin 256) :
    decomposeVector α (fun t ↦ AdjoinRoot.mk _ (v t)) i j =
      decompose α (((v i) %ₘ (X ^ 256 + 1)).coeff j) :=
  decomposeCoeffs_mk_apply α (v i) j

end Cslib.Crypto.Signatures.MLDSA
