/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Protocols.Garbling.AffineWireLabels
public import Cslib.Probability.PMF
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Bit composition, CRT reconstruction and constant division gadgets

Three gadgets that let a garbling scheme for mixed circuits over `ZMod (p ^ k)` move between
boolean and arithmetic wires and emulate arithmetic modulo any `N`:

* `bitComp` inverts the base-`p` bit decomposition `bitDecomp`. The garbled table `linBCTable`
  of a linear bit composition gives the evaluator the affine label of `∑ i, c i * z i`. When the
  key shares are a uniform additive sharing, the unmasked active rows `B i + (c i * z i) • A`,
  which the evaluator gets by removing the pads, are a uniform additive sharing of the output
  label.
* For positive pairwise coprime moduli with product `N`, the CRT combination `crtCombination` of
  the residues of `x` is congruent to `x` modulo `N` and at most `(N - 1) ^ 2`.
* The gates `divStar` and `modStar` over `ZMod (p ^ (2 * k + 1))` divide exactly by a public
  constant `N ≥ 1` on inputs below `p ^ k`, so when `N ^ 2 ≤ p ^ k` they reduce the CRT
  combination modulo `N`.

The main statement is `arithmetic_garbling_gadgets`.

## References

* Hanjun Li and Tianren Liu, [How to Garble Mixed Circuits that Combine Boolean and Arithmetic
  Computations](https://doi.org/10.1007/978-3-031-58751-1_12), Advances in Cryptology – EUROCRYPT
  2024, Part VI, LNCS 14656, 2024, pp. 331–360: §2, pp. 335–336 (base-`p` bit representation),
  §4.1, Fig. 5 and Lemma 4, pp. 347–349 (linear bit composition), §4.2 and Lemma 5, p. 350
  (the gates `div*_N` and `mod*_N`), and §5, p. 351 (CRT).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.Garbling

open scoped BigOperators
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)

/-- **Base-$p$ bit decomposition.** For natural numbers $p$ and $k$, the base-$p$ bit
decomposition of a residue $x \in \mathbb{Z}/p^k$, with representative
$\bar x \in \{0, \dots, p^k - 1\}$, consists of the bits $x_{i,j}$ for digit positions
$0 \le i < k$ and bit positions $0 \le j < \lceil \log_2 p \rceil$: the bit $x_{i,j}$ is bit $j$
of the base-$p$ digit $\lfloor \bar x / p^i \rfloor \bmod p$. For $p \ge 2$ these are the $k$
base-$p$ digits of $\bar x$, each written with $\lceil \log_2 p \rceil$ bits.

Source: introduced here, for the base-$p$ bit representation of H. Li and T. Liu, *How to Garble
Mixed Circuits that Combine Boolean and Arithmetic Computations*, EUROCRYPT 2024, §2, p. 335,
and its Eq. (1), p. 336, which are stated there for a prime $p$. -/
def bitDecomp (p k : ℕ) (x : ZMod (p ^ k)) : Fin k → Fin (Nat.clog 2 p) → Bool :=
  fun i j => (x.val / p ^ (i : ℕ) % p).testBit j

/-- **Bit composition into $\mathbb{Z}/p^k$.** For natural numbers $p$ and $k$, the bit
composition of bits $z_{i,j}$, for digit positions $0 \le i < k$ and bit positions
$0 \le j < \lceil \log_2 p \rceil$, is the residue in $\mathbb{Z}/p^k$ of
$\sum_{i,j} p^i 2^j z_{i,j}$, where a bit counts as $0$ or $1$.

Source: introduced here, for the bit-composition gate of H. Li and T. Liu, *How to Garble Mixed
Circuits that Combine Boolean and Arithmetic Computations*, EUROCRYPT 2024, §2, pp. 335–336
(the identity $x = \sum_{i,j} p^i 2^j x_{i,j}$ and the gate in §2.1), which are stated there for a
prime $p$. -/
def bitComp (p k : ℕ) (z : Fin k → Fin (Nat.clog 2 p) → Bool) : ZMod (p ^ k) :=
  ((∑ i : Fin k, ∑ j : Fin (Nat.clog 2 p), p ^ (i : ℕ) * 2 ^ (j : ℕ) * (z i j).toNat : ℕ) :
    ZMod (p ^ k))

/-- **Garbled linear bit-composition table.** Let $R$ be a ring, $\Lambda$ a set of boolean
labels, and $m$ and $\ell$ natural numbers. Take a slope $A \in R^\ell$, key shares
$B_0, \dots, B_{m-1} \in R^\ell$, coefficients $c_0, \dots, c_{m-1} \in R$, boolean wire keys
$K_i : \{0, 1\} \to \Lambda$ with colour bits $\alpha_i$, and a hash $H$ that maps a label and an
index $i$ to a pad in $R^\ell$. For a bit $\beta$, the row of index $i$ and colour
$\beta \oplus \alpha_i$ holds the pad $H(K_i(\beta), i)$ plus the affine label
$B_i + c_i \beta A$, where $\beta$ counts as $0$ or $1$ in $R$.

Source: introduced here, for the garbling algorithm linBC.Garb of H. Li and T. Liu, *How to Garble
Mixed Circuits that Combine Boolean and Arithmetic Computations*, EUROCRYPT 2024, §4.1, Fig. 5,
p. 348, which is stated there over $\mathbb{Z}/p^k$ for a prime $p$, with a random oracle as the
hash and the pad XORed into the row; here the pad is added in $R^\ell$. -/
def linBCTable {R Λ : Type*} [Ring R] {m ℓ : ℕ} (H : Λ → Fin m → Fin ℓ → R)
    (K : Fin m → Bool → Λ) (α : Fin m → Bool) (A : Fin ℓ → R) (c : Fin m → R)
    (B : Fin m → Fin ℓ → R) (i : Fin m) (b : Bool) : Fin ℓ → R :=
  H (K i (b ^^ α i)) i + affineWireLabel A (B i, c i * ((b ^^ α i).toNat : R))

/-- **CRT combination.** For positive moduli $m_0, \dots, m_{r-1}$ with product $N$, let
$M_i = N/m_i$, and let $u_i \in \{0, \dots, m_i - 1\}$ be the residue with
$M_i u_i \equiv \gcd(M_i, m_i) \pmod{m_i}$ that the extended Euclidean algorithm gives; for
pairwise coprime moduli, $u_i$ is the inverse of $M_i$ modulo $m_i$. The CRT combination of the
residues of $x \in \mathbb{N}$ is the natural number $\sum_i M_i u_i \, (x \bmod m_i)$, not
reduced modulo $N$.

Source: introduced here, for the constants $c_i$ with $x = \sum_i c_i x^{(i)} \bmod N$ of
H. Li and T. Liu, *How to Garble Mixed Circuits that Combine Boolean and Arithmetic
Computations*, EUROCRYPT 2024, §5, p. 351, which is stated there for pairwise coprime prime-power
moduli. -/
def crtCombination {r : ℕ} (m : Fin r → ℕ) (x : ℕ) : ℕ :=
  ∑ i, (∏ j, m j) / m i * ((((∏ j, m j) / m i : ℕ) : ZMod (m i))⁻¹).val * (x % m i)

/-- **Constant-division gate.** For natural numbers $p$, $k$ and $N \ge 1$, let
$k_E = \lceil \log_p N \rceil$, the least $e$ with $p^e \ge N$ when $p \ge 2$ (and $0$ when
$p \le 1$), and let $c = \lceil p^{k + k_E}/N \rceil$. The gate $\mathrm{div}^*_N$ maps
$x \in \mathbb{Z}/p^{2k+1}$, with representative $\bar x \in \{0, \dots, p^{2k+1} - 1\}$, to the
residue of $\lfloor (c \bar x \bmod p^{2k+1}) / p^{k + k_E} \rfloor$: it multiplies by the
public constant $c$ and then drops the $k + k_E$ low base-$p$ digits.

Source: H. Li and T. Liu, *How to Garble Mixed Circuits that Combine Boolean and Arithmetic
Computations*, EUROCRYPT 2024, §4.2, p. 350 (the gate after Lemma 5), which is stated there for
a prime $p$. -/
def divStar (p k N : ℕ) (x : ZMod (p ^ (2 * k + 1))) : ZMod (p ^ (2 * k + 1)) :=
  ((((p ^ (k + Nat.clog p N) + N - 1) / N : ℕ) * x).val / p ^ (k + Nat.clog p N) : ℕ)

/-- **Remainder gate.** For natural numbers $p$, $k$ and $N \ge 1$, the gate $\mathrm{mod}^*_N$
maps $x \in \mathbb{Z}/p^{2k+1}$ to $x - N \, \mathrm{div}^*_N(x)$, where $\mathrm{div}^*_N$ is
the constant-division gate: with $k_E = \lceil \log_p N \rceil$ and
$c = \lceil p^{k + k_E}/N \rceil$, it maps $x$, with representative
$\bar x \in \{0, \dots, p^{2k+1} - 1\}$, to the residue of
$\lfloor (c \bar x \bmod p^{2k+1}) / p^{k + k_E} \rfloor$.

Source: H. Li and T. Liu, *How to Garble Mixed Circuits that Combine Boolean and Arithmetic
Computations*, EUROCRYPT 2024, §4.2, p. 350 (the gate after Lemma 5), which is stated there for
a prime $p$. -/
def modStar (p k N : ℕ) (x : ZMod (p ^ (2 * k + 1))) : ZMod (p ^ (2 * k + 1)) :=
  x - N * divStar p k N x

/-! ### Bit composition -/

-- A natural number below `2 ^ w` is the sum of its first `w` bits.
private theorem sum_pow_mul_testBit (w : ℕ) :
    ∀ d : ℕ, d < 2 ^ w → ∑ j : Fin w, 2 ^ (j : ℕ) * (d.testBit j).toNat = d := by
  induction w with
  | zero =>
    intro d hd
    simp only [pow_zero, Nat.lt_one_iff] at hd
    simp [hd]
  | succ w ih =>
    intro d hd
    rw [Fin.sum_univ_succ]
    have hhalf : d / 2 < 2 ^ w := by
      rw [pow_succ] at hd
      omega
    have hsum : ∑ j : Fin w, 2 ^ ((j.succ : Fin (w + 1)) : ℕ) * (d.testBit j.succ).toNat =
        2 * (d / 2) := by
      rw [← ih (d / 2) hhalf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.val_succ, Nat.testBit_succ, pow_succ]
      ring
    rw [hsum]
    simp only [Fin.val_zero, pow_zero, one_mul, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one d with h | h <;> simp [h] <;> omega

-- A natural number below `p ^ k` is the sum of its first `k` base-`p` digits.
private theorem sum_pow_mul_digit (p : ℕ) (k : ℕ) :
    ∀ v : ℕ, v < p ^ k → ∑ i : Fin k, p ^ (i : ℕ) * (v / p ^ (i : ℕ) % p) = v := by
  induction k with
  | zero =>
    intro v hv
    simp only [pow_zero, Nat.lt_one_iff] at hv
    simp [hv]
  | succ k ih =>
    intro v hv
    rw [Fin.sum_univ_succ]
    have hp : 0 < p := by
      rcases Nat.eq_zero_or_pos p with h | h
      · subst h
        simp at hv
      · exact h
    have hdiv : v / p < p ^ k := by
      rw [pow_succ] at hv
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hsum : ∑ i : Fin k, p ^ ((i.succ : Fin (k + 1)) : ℕ) * (v / p ^ ((i.succ : Fin (k + 1)) :
        ℕ) % p) = p * (v / p) := by
      rw [← ih (v / p) hdiv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, pow_succ, Nat.div_div_eq_div_mul, mul_comm (p ^ (i : ℕ)) p]
      ring
    rw [hsum]
    simp only [Fin.val_zero, pow_zero, one_mul, Nat.div_one]
    exact Nat.mod_add_div v p

private theorem bitComp_bitDecomp {p : ℕ} (hp : 1 < p) (k : ℕ) (x : ZMod (p ^ k)) :
    bitComp p k (bitDecomp p k x) = x := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k (by omega)⟩
  have hinner : ∀ i : Fin k, ∑ j : Fin (Nat.clog 2 p),
      p ^ (i : ℕ) * 2 ^ (j : ℕ) * (bitDecomp p k x i j).toNat =
        p ^ (i : ℕ) * (x.val / p ^ (i : ℕ) % p) := by
    intro i
    have hdigit : x.val / p ^ (i : ℕ) % p < 2 ^ Nat.clog 2 p :=
      lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.le_pow_clog one_lt_two p)
    rw [← sum_pow_mul_testBit _ _ hdigit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [bitDecomp]
    ring
  unfold bitComp
  rw [Finset.sum_congr rfl fun i _ => hinner i, sum_pow_mul_digit p k x.val (ZMod.val_lt x)]
  exact ZMod.natCast_zmod_val x

/-! ### Linear bit composition -/

-- The affine label as a vector: the key plus the value times the slope.
private theorem affineWireLabel_eq {R : Type*} [Ring R] {ℓ : ℕ} (A k : Fin ℓ → R) (v : R) :
    affineWireLabel A (k, v) = k + v • A := by
  funext j
  simp [affineWireLabel_apply]

private theorem linBC_eval {R Λ : Type*} [Ring R] {m ℓ : ℕ} (H : Λ → Fin m → Fin ℓ → R)
    (K : Fin m → Bool → Λ) (α : Fin m → Bool) (A B : Fin ℓ → R) (c : Fin m → R)
    (Bs : Fin m → Fin ℓ → R) (hB : ∑ i, Bs i = B) (z : Fin m → Bool) :
    ∑ i, (linBCTable H K α A c Bs i (z i ^^ α i) - H (K i (z i)) i) =
      affineWireLabel A (B, ∑ i, c i * ((z i).toNat : R)) := by
  have hrow : ∀ i, linBCTable H K α A c Bs i (z i ^^ α i) - H (K i (z i)) i =
      (1 : R) • affineWireLabel A (Bs i, c i * ((z i).toNat : R)) := by
    intro i
    simp [linBCTable]
  rw [Finset.sum_congr rfl fun i _ => hrow i, affineWireLabel_sum_smul]
  simp [hB]

private theorem linBC_private {R : Type*} [Ring R] [Fintype R] {m ℓ : ℕ}
    (A B : Fin ℓ → R) (c : Fin (m + 1) → R) (z : Fin (m + 1) → Bool) :
    (uniformOfFintype (Fin m → Fin ℓ → R)).map
        (fun s i => affineWireLabel A
          (Fin.snoc (α := fun _ => Fin ℓ → R) s (B - ∑ j, s j) i, c i * ((z i).toNat : R))) =
      (uniformOfFintype (Fin m → Fin ℓ → R)).map
        (fun s => Fin.snoc (α := fun _ => Fin ℓ → R) s
          (affineWireLabel A (B, ∑ i, c i * ((z i).toNat : R)) - ∑ j, s j)) := by
  classical
  let d : Fin (m + 1) → Fin ℓ → R := fun i => (c i * ((z i).toNat : R)) • A
  let e : (Fin m → Fin ℓ → R) ≃ (Fin m → Fin ℓ → R) := Equiv.addRight fun j => d j.castSucc
  have hsmul : (∑ i, c i * ((z i).toNat : R)) • A = ∑ j : Fin m, d j.castSucc + d (Fin.last m) := by
    rw [Finset.sum_smul, ← Fin.sum_univ_castSucc]
  have hcomp : (fun (s : Fin m → Fin ℓ → R) (i : Fin (m + 1)) => affineWireLabel A
        (Fin.snoc (α := fun _ => Fin ℓ → R) s (B - ∑ j, s j) i, c i * ((z i).toNat : R))) =
      (fun s => Fin.snoc (α := fun _ => Fin ℓ → R) s
        (affineWireLabel A (B, ∑ i, c i * ((z i).toNat : R)) - ∑ j, s j)) ∘ e := by
    funext s i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, Fin.snoc_last, affineWireLabel_eq, hsmul, e,
        Equiv.coe_addRight, Pi.add_apply, Finset.sum_add_distrib, d]
      abel
    · simp only [Function.comp_apply, Fin.snoc_castSucc, affineWireLabel_eq, e,
        Equiv.coe_addRight, Pi.add_apply, d]
  rw [hcomp, ← PMF.map_comp, uniformOfFintype_map_equiv]

/-! ### Constant division -/

-- Lemma 5 of Li and Liu: multiplying by `⌈D / N⌉` and dividing by `D = p ^ (k + e)` divides by
-- `N` on inputs below `p ^ k`, when `N ≤ p ^ e`.
private theorem div_mul_ceil_div {p k e N x : ℕ} (hp : 0 < p) (hN : 0 < N) (hNe : N ≤ p ^ e)
    (hx : x < p ^ k) :
    (p ^ (k + e) + N - 1) / N * x / p ^ (k + e) = x / N := by
  obtain ⟨D, hD⟩ : ∃ D, D = p ^ (k + e) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (D + N - 1) / N := ⟨_, rfl⟩
  rw [← hD, ← hc]
  have hDpos : 0 < D := hD ▸ pow_pos hp _
  -- `D ≤ c * N < D + N`, from `D + N - 1 = N * c + r` with `r < N`
  obtain ⟨t, ht⟩ : ∃ t, t = c * N := ⟨_, rfl⟩
  have hdm : D + N - 1 = t + (D + N - 1) % N := by
    rw [ht, hc, mul_comm]
    exact (Nat.div_add_mod (D + N - 1) N).symm
  have hr : (D + N - 1) % N < N := Nat.mod_lt _ hN
  have hcN₁ : D ≤ c * N := by omega
  have hcN₂ : c * N < D + N := by omega
  have hxe : x * p ^ e < D := by
    rw [hD, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hx (pow_pos hp e)
  apply Nat.div_eq_of_lt_le
  · -- `(x / N) * D ≤ c * x`
    calc x / N * D ≤ x / N * (c * N) := Nat.mul_le_mul_left _ hcN₁
      _ = c * (x / N * N) := by ring
      _ ≤ c * x := Nat.mul_le_mul_left _ (Nat.div_mul_le_self x N)
  · -- `c * x < (x / N + 1) * D`
    have hx1 : x + 1 ≤ (x / N + 1) * N := by
      have := Nat.lt_mul_div_succ x hN
      nlinarith
    have hkey : N * (c * x) < (x + 1) * D := by
      calc N * (c * x) = x * (c * N) := by ring
        _ ≤ x * (D + p ^ e) := Nat.mul_le_mul_left _ (by omega)
        _ = x * D + x * p ^ e := by ring
        _ < x * D + D := by omega
        _ = (x + 1) * D := by ring
    have : N * (c * x) < N * ((x / N + 1) * D) := by
      calc N * (c * x) < (x + 1) * D := hkey
        _ ≤ (x / N + 1) * N * D := Nat.mul_le_mul_right _ hx1
        _ = N * ((x / N + 1) * D) := by ring
    exact Nat.lt_of_mul_lt_mul_left this

-- The constant of `divStar` is at most `p ^ (k + 1)`, so its products stay below `p ^ (2k+1)`.
private theorem ceil_div_le {p k N : ℕ} (hp : 1 < p) (hN : 0 < N) :
    (p ^ (k + Nat.clog p N) + N - 1) / N ≤ p ^ (k + 1) := by
  rcases Nat.lt_or_ge 1 N with hN1 | hN1
  · -- `p ^ (clog p N - 1) < N`, so `p ^ (k + clog p N) < N * p ^ (k + 1)`
    have hlt := Nat.pow_pred_clog_lt_self p hN1
    have hpos : 0 < Nat.clog p N := Nat.clog_pos hp hN1
    have hD : p ^ (k + Nat.clog p N) < N * p ^ (k + 1) := by
      have : k + Nat.clog p N = (k + 1) + (Nat.clog p N).pred := by
        rw [Nat.pred_eq_sub_one]
        omega
      rw [this, pow_add, mul_comm N]
      exact Nat.mul_lt_mul_of_pos_left hlt (pow_pos (by omega) _)
    apply Nat.le_of_lt_succ
    apply Nat.div_lt_of_lt_mul
    obtain ⟨t, ht⟩ : ∃ t, t = N * p ^ (k + 1) := ⟨_, rfl⟩
    have : N * (p ^ (k + 1)).succ = t + N := by rw [ht, Nat.succ_eq_add_one, mul_add, mul_one]
    rw [this]
    omega
  · have hN1' : N = 1 := by omega
    subst hN1'
    simp only [Nat.clog_of_right_le_one le_rfl, add_zero, Nat.add_sub_cancel, Nat.div_one]
    exact Nat.pow_le_pow_right (by omega) (by omega)

private theorem divStar_modStar {p : ℕ} (hp : 1 < p) (k N : ℕ) (hN : 1 ≤ N)
    (x : ZMod (p ^ (2 * k + 1))) (hx : x.val < p ^ k) :
    (divStar p k N x).val = x.val / N ∧ (modStar p k N x).val = x.val % N := by
  have : NeZero (p ^ (2 * k + 1)) := ⟨pow_ne_zero _ (by omega)⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (p ^ (k + Nat.clog p N) + N - 1) / N := ⟨_, rfl⟩
  have hpk : p ^ k < p ^ (2 * k + 1) := Nat.pow_lt_pow_right hp (by omega)
  have hcx : c * x.val < p ^ (2 * k + 1) := by
    rcases Nat.eq_zero_or_pos x.val with h0 | hpos
    · rw [h0, mul_zero]
      exact pow_pos (by omega) _
    · calc c * x.val ≤ p ^ (k + 1) * x.val := Nat.mul_le_mul_right _ (hc ▸ ceil_div_le hp hN)
        _ < p ^ (k + 1) * p ^ k := Nat.mul_lt_mul_of_pos_left hx (pow_pos (by omega) _)
        _ = p ^ (2 * k + 1) := by rw [← pow_add]; ring_nf
  have hval : ((c : ZMod (p ^ (2 * k + 1))) * x).val = c * x.val := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
    exact Nat.mod_eq_of_lt hcx
  have hq : c * x.val / p ^ (k + Nat.clog p N) = x.val / N := by
    rw [hc]
    exact div_mul_ceil_div (by omega) hN (Nat.le_pow_clog hp N) hx
  have hdiv : divStar p k N x = ((x.val / N : ℕ) : ZMod (p ^ (2 * k + 1))) := by
    simp only [divStar]
    rw [← hc, hval, hq]
  have hqlt : x.val / N < p ^ (2 * k + 1) := lt_of_le_of_lt (Nat.div_le_self _ _) (hx.trans hpk)
  have hNqlt : N * (x.val / N) < p ^ (2 * k + 1) :=
    lt_of_le_of_lt (Nat.mul_div_le _ _) (hx.trans hpk)
  refine ⟨by rw [hdiv, ZMod.val_cast_of_lt hqlt], ?_⟩
  have hNq : (N : ZMod (p ^ (2 * k + 1))) * ((x.val / N : ℕ) : ZMod (p ^ (2 * k + 1))) =
      ((N * (x.val / N) : ℕ) : ZMod (p ^ (2 * k + 1))) := by
    push_cast
    ring
  simp only [modStar]
  rw [hdiv, hNq, ZMod.val_sub (by rw [ZMod.val_cast_of_lt hNqlt]; exact Nat.mul_div_le _ _),
    ZMod.val_cast_of_lt hNqlt]
  exact Nat.mod_eq_sub_mul_div.symm

/-! ### CRT reconstruction -/

-- The product of positive natural numbers is at least one plus the sum of their predecessors.
private theorem sum_sub_one_add_one_le_prod {ι : Type*} (s : Finset ι) (a : ι → ℕ)
    (ha : ∀ i ∈ s, 0 < a i) : ∑ i ∈ s, (a i - 1) + 1 ≤ ∏ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have hP := ih fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hj0 := ha j (Finset.mem_insert_self j s)
    obtain ⟨u, hu⟩ : ∃ u, a j = u + 1 := ⟨a j - 1, by omega⟩
    rw [hu, Nat.add_sub_cancel]
    calc u + ∑ i ∈ s, (a i - 1) + 1
        ≤ u * ∑ i ∈ s, (a i - 1) + (u + ∑ i ∈ s, (a i - 1) + 1) := Nat.le_add_left _ _
      _ = (u + 1) * (∑ i ∈ s, (a i - 1) + 1) := by ring
      _ ≤ (u + 1) * ∏ i ∈ s, a i := Nat.mul_le_mul_left _ hP

private theorem crtCombination_spec {r : ℕ} (m : Fin r → ℕ) (hm : ∀ i, 0 < m i)
    (hcop : Pairwise fun i j => (m i).Coprime (m j)) (x : ℕ) :
    crtCombination m x ≡ x [MOD ∏ i, m i] ∧ crtCombination m x ≤ ((∏ i, m i) - 1) ^ 2 := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, N = ∏ i, m i := ⟨_, rfl⟩
  have hcofactor : ∀ i, N / m i = ∏ j ∈ Finset.univ.erase i, m j := by
    intro i
    rw [hN, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Nat.mul_div_cancel _ (hm i)]
  have hNpos : 0 < N := hN ▸ Finset.prod_pos fun i _ => hm i
  have hcomb : crtCombination m x =
      ∑ i, N / m i * (((N / m i : ℕ) : ZMod (m i))⁻¹).val * (x % m i) := by
    rw [crtCombination, hN]
  rw [← hN, hcomb]
  -- congruence modulo each modulus
  have hmodj : ∀ j, ∑ i, N / m i * (((N / m i : ℕ) : ZMod (m i))⁻¹).val * (x % m i) ≡
      x [MOD m j] := by
    intro j
    have : NeZero (m j) := ⟨(hm j).ne'⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [Finset.sum_eq_single j]
    · have hcopj : (N / m j).Coprime (m j) := by
        rw [hcofactor j]
        exact Nat.Coprime.prod_left fun i hi => hcop (Finset.ne_of_mem_erase hi)
      rw [ZMod.natCast_zmod_val, ZMod.natCast_mod, ZMod.coe_mul_inv_eq_one _ hcopj, one_mul]
    · intro i _ hij
      have hdvd : m j ∣ N / m i := by
        rw [hcofactor i]
        exact Finset.dvd_prod_of_mem m (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdvd]
      ring
    · simp
  refine ⟨?_, ?_⟩
  · have hNcast : (N : ℤ) = ∏ i, (m i : ℤ) := by rw [hN, Nat.cast_prod]
    rw [Nat.modEq_iff_dvd, hNcast]
    exact Fintype.prod_dvd_of_coprime
      (fun i j hij => Nat.isCoprime_iff_coprime.mpr (hcop hij))
      fun j => Nat.modEq_iff_dvd.mp (hmodj j)
  · have hterm : ∀ i, N / m i * (((N / m i : ℕ) : ZMod (m i))⁻¹).val * (x % m i) ≤
        (N - 1) * (m i - 1) := by
      intro i
      have : NeZero (m i) := ⟨(hm i).ne'⟩
      have hval : (((N / m i : ℕ) : ZMod (m i))⁻¹).val ≤ m i - 1 := by
        have := ZMod.val_lt (((N / m i : ℕ) : ZMod (m i))⁻¹)
        omega
      have hmod : x % m i ≤ m i - 1 := by
        have := Nat.mod_lt x (hm i)
        omega
      have hdvd : m i ∣ N := hN ▸ Finset.dvd_prod_of_mem m (Finset.mem_univ i)
      have h1 : N / m i * m i = N := Nat.div_mul_cancel hdvd
      have h2 : 0 < N / m i := Nat.div_pos (Nat.le_of_dvd hNpos hdvd) (hm i)
      have hcoef : N / m i * (m i - 1) ≤ N - 1 := by
        rw [Nat.mul_sub_one, h1]
        omega
      calc N / m i * (((N / m i : ℕ) : ZMod (m i))⁻¹).val * (x % m i)
          ≤ N / m i * (m i - 1) * (m i - 1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hval) hmod
        _ ≤ (N - 1) * (m i - 1) := Nat.mul_le_mul_right _ hcoef
    have hsum : ∑ i, (m i - 1) ≤ N - 1 := by
      have := sum_sub_one_add_one_le_prod Finset.univ m fun i _ => hm i
      rw [← hN] at this
      omega
    calc ∑ i, N / m i * (((N / m i : ℕ) : ZMod (m i))⁻¹).val * (x % m i)
        ≤ ∑ i, (N - 1) * (m i - 1) := Finset.sum_le_sum fun i _ => hterm i
      _ = (N - 1) * ∑ i, (m i - 1) := by rw [Finset.mul_sum]
      _ ≤ (N - 1) * (N - 1) := Nat.mul_le_mul_left _ hsum
      _ = (N - 1) ^ 2 := by ring

/-! ### The gadgets -/

/-- **Bit composition, CRT reconstruction and constant division gadgets for arithmetic
garbling.** Let $p$ be a prime and $k \ge 1$. A residue $x \in \mathbb{Z}/p^n$ has a
representative $\bar x \in \{0, \dots, p^n - 1\}$, and a bit counts as $0$ or $1$.

1. *Bit composition.* Over $\mathbb{Z}/p^k$, bit composition inverts bit decomposition: writing
   $x$ as its $k$ base-$p$ digits of $\lceil \log_2 p \rceil$ bits each and composing the bits
   gives back $x$.
2. *Linear bit composition: correctness.* Let $R = \mathbb{Z}/p^k$, let $m$ and $\ell$ be natural
   numbers, let $A, B \in R^\ell$ be the slope and key of the output wire, whose label of
   $v \in R$ is $B + vA$, let $c_0, \dots, c_{m-1} \in R$, and let
   $B_0, \dots, B_{m-1} \in R^\ell$ be key shares with $\sum_i B_i = B$. For boolean wire keys
   $K_i$ with colour bits $\alpha_i$ and every hash $H$, take the garbled linear bit-composition
   table, whose row of index $i$ and colour $\beta \oplus \alpha_i$ holds
   $H(K_i(\beta), i) + B_i + c_i \beta A$. For input bits $z_0, \dots, z_{m-1}$, an evaluator who
   holds the labels $K_i(z_i)$ and the colours $z_i \oplus \alpha_i$ subtracts $H(K_i(z_i), i)$
   from the row of index $i$ and colour $z_i \oplus \alpha_i$ and sums over $i$; this gives the
   label $B + (\sum_i c_i z_i) A$ of $\sum_i c_i z_i$.
3. *Linear bit composition: privacy.* Take such a table for $m + 1$ input bits, so with
   $2(m + 1)$ rows, and let the key shares be a uniform additive sharing of $B$:
   $B_0, \dots, B_{m-1}$ independent and uniform on $R^\ell$, and $B_m = B - \sum_{i < m} B_i$.
   The unmasked active rows $B_i + c_i z_i A$, for $0 \le i \le m$, which the evaluator gets
   from the rows of colour $z_i \oplus \alpha_i$ by removing the pads, have the law of a
   uniform additive sharing, built the same way, of the output label $B + (\sum_i c_i z_i) A$.
4. *CRT reconstruction.* For positive pairwise coprime moduli $m_0, \dots, m_{r-1}$ with product
   $N$ and every $x \in \mathbb{N}$, the CRT combination $y$ of the residues of $x$ satisfies
   $y \equiv x \pmod N$ and $y \le (N - 1)^2$. If moreover $N^2 \le p^k$, the remainder gate
   $\mathrm{mod}^*_N$ over $\mathbb{Z}/p^{2k+1}$ maps the residue of $y$ to the residue whose
   representative is $x \bmod N$.
5. *Exact constant division.* For $N \ge 1$, let $k_E = \lceil \log_p N \rceil$ and
   $c = \lceil p^{k + k_E}/N \rceil$, and let $\mathrm{div}^*_N$ map
   $x \in \mathbb{Z}/p^{2k+1}$ to the residue of
   $\lfloor (c \bar x \bmod p^{2k+1}) / p^{k + k_E} \rfloor$ and $\mathrm{mod}^*_N$ map $x$ to
   $x - N \, \mathrm{div}^*_N(x)$. For every $x$ with $\bar x < p^k$, the representative of
   $\mathrm{div}^*_N(x)$ is $\lfloor \bar x / N \rfloor$ and that of $\mathrm{mod}^*_N(x)$ is
   $\bar x \bmod N$.

The hypothesis $k \ge 1$ is part of the setting; the proof does not use it. The CRT combination
in clause 4 is $\sum_i M_i u_i (x \bmod m_i)$, where $M_i = N/m_i$ and
$u_i \in \{0, \dots, m_i - 1\}$ is the inverse of $M_i$ modulo $m_i$.

Source: H. Li and T. Liu, *How to Garble Mixed Circuits that Combine Boolean and Arithmetic
Computations*, EUROCRYPT 2024, LNCS 14656: §2, pp. 335–336 (base-$p$ bit representation and the
bit-composition gate), §4.1, Fig. 5, Lemma 4 and its proof, pp. 347–349 (the linear
bit-composition gadget, its correctness, and the additive sharing of the unmasked active
rows), §4.2, Lemma 5 and the gates $\mathrm{div}^*_N$ and
$\mathrm{mod}^*_N$, p. 350, and §5, p. 351 (constants $c_i$ with
$x = \sum_i c_i x^{(i)} \bmod N$ and the bound $\sum_i c_i x^{(i)} < N^2$; the constants
$M_i u_i$ and the bound $(N - 1)^2$ are derived here), which are stated there for a prime $p$,
with a random oracle as the hash, the pad XORed into the row, prime-power moduli in §5, and
$p^k > N^2$. -/
theorem arithmetic_garbling_gadgets (p : ℕ) [hp : Fact p.Prime] (k : ℕ) (_hk : 1 ≤ k) :
    (∀ x : ZMod (p ^ k), bitComp p k (bitDecomp p k x) = x) ∧
    (∀ {Λ : Type*} {m ℓ : ℕ} (H : Λ → Fin m → Fin ℓ → ZMod (p ^ k)) (K : Fin m → Bool → Λ)
        (α : Fin m → Bool) (A B : Fin ℓ → ZMod (p ^ k)) (c : Fin m → ZMod (p ^ k))
        (Bs : Fin m → Fin ℓ → ZMod (p ^ k)), ∑ i, Bs i = B → ∀ z : Fin m → Bool,
      ∑ i, (linBCTable H K α A c Bs i (z i ^^ α i) - H (K i (z i)) i) =
        affineWireLabel A (B, ∑ i, c i * ((z i).toNat : ZMod (p ^ k)))) ∧
    (∀ {m ℓ : ℕ} (A B : Fin ℓ → ZMod (p ^ k)) (c : Fin (m + 1) → ZMod (p ^ k))
        (z : Fin (m + 1) → Bool),
      (uniformOfFintype (Fin m → Fin ℓ → ZMod (p ^ k))).map
          (fun s i => affineWireLabel A (Fin.snoc (α := fun _ => Fin ℓ → ZMod (p ^ k)) s
            (B - ∑ j, s j) i, c i * ((z i).toNat : ZMod (p ^ k)))) =
        (uniformOfFintype (Fin m → Fin ℓ → ZMod (p ^ k))).map
          (fun s => Fin.snoc (α := fun _ => Fin ℓ → ZMod (p ^ k)) s
            (affineWireLabel A (B, ∑ i, c i * ((z i).toNat : ZMod (p ^ k))) - ∑ j, s j))) ∧
    (∀ {r : ℕ} (m : Fin r → ℕ), (∀ i, 0 < m i) → Pairwise (fun i j => (m i).Coprime (m j)) →
      ∀ x : ℕ, crtCombination m x ≡ x [MOD ∏ i, m i] ∧
        crtCombination m x ≤ ((∏ i, m i) - 1) ^ 2 ∧
        ((∏ i, m i) ^ 2 ≤ p ^ k →
          (modStar p k (∏ i, m i) (crtCombination m x : ZMod (p ^ (2 * k + 1)))).val =
            x % ∏ i, m i)) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ x : ZMod (p ^ (2 * k + 1)), x.val < p ^ k →
      (divStar p k N x).val = x.val / N ∧ (modStar p k N x).val = x.val % N) := by
  have hp1 : 1 < p := hp.out.one_lt
  refine ⟨bitComp_bitDecomp hp1 k, fun H K α A B c Bs hB z => linBC_eval H K α A B c Bs hB z,
    fun A B c z => linBC_private A B c z, fun m hm hcop x => ?_,
    fun N hN x hx => divStar_modStar hp1 k N hN x hx⟩
  obtain ⟨hcong, hle⟩ := crtCombination_spec m hm hcop x
  refine ⟨hcong, hle, fun hNk => ?_⟩
  have hNpos : 0 < ∏ i, m i := Finset.prod_pos fun i _ => hm i
  have hlt : crtCombination m x < p ^ k := by
    refine lt_of_le_of_lt hle (lt_of_lt_of_le ?_ hNk)
    exact Nat.pow_lt_pow_left (by omega) (by norm_num)
  have hlt' : crtCombination m x < p ^ (2 * k + 1) :=
    hlt.trans (Nat.pow_lt_pow_right hp1 (by omega))
  have hv : (crtCombination m x : ZMod (p ^ (2 * k + 1))).val = crtCombination m x :=
    ZMod.val_cast_of_lt hlt'
  rw [(divStar_modStar hp1 k _ hNpos _ (by rw [hv]; exact hlt)).2, hv]
  exact hcong

end Cslib.Crypto.Protocols.Garbling
