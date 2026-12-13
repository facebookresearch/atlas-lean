/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Fourier.FFT.Correctness
public import MathlibExt.Analysis.Fourier.FastFourierTransform
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Init.Data.Array.Lemmas

/-!
# The actual radix-two executor returns every DFT coefficient

The proof reuses the existing Complex Cooley–Tukey identity. Its input samples
are the actual Vector entries, extended by zero through canonical Array.getD.
Primitive roots justify the squared child root and the high-half minus sign.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.TimeM

open MathlibExt.Analysis.Fourier.FastFourierTransformWanted

private theorem fftSample_eq {n : Nat} (xs : Vector ℂ n) (j : Nat) (hj : j < n) :
    xs.toArray.getD j 0 = xs[j] := by
  exact (Array.getElem_eq_getD (h := by simpa using hj) 0).symm

/-- Let `ys : Vector ℂ m`, `xs : Vector ℂ n` and `idx : ℕ → ℕ` with `idx j < n` and
`ys[j] = xs[idx j]` for every `j < m`. Then, for every root and frequency, the length-`m` DFT sum
of `j ↦ ys.toArray.getD j 0` equals the length-`m` DFT sum of `j ↦ xs.toArray.getD (idx j) 0`. -/
private theorem dftSum_getD_reindex {m n : Nat} (root : ℂ) (ys : Vector ℂ m) (xs : Vector ℂ n)
    (idx : Nat → Nat) (hidx : ∀ j, j < m → idx j < n)
    (hys : ∀ j (hj : j < m), ys[j] = xs[idx j]'(hidx j hj)) (k : Nat) :
    dftSum m root (fun j => ys.toArray.getD j 0) k =
      dftSum m root (fun j => xs.toArray.getD (idx j) 0) k := by
  unfold dftSum
  apply Finset.sum_congr rfl
  intro j hj
  have h : j < m := Finset.mem_range.mp hj
  dsimp only
  rw [fftSample_eq ys j h, fftSample_eq xs (idx j) (hidx j h), hys j h]

private theorem fftSplit_dft_even (d : Nat) (root : ℂ)
    (xs : Vector ℂ (2 ^ (d + 1))) (k : Nat) :
    dftSum (2 ^ d) root (fun j => (fftSplit xs).ret.1.toArray.getD j 0) k =
      dftSum (2 ^ d) root (fun j => xs.toArray.getD (2 * j) 0) k :=
  dftSum_getD_reindex root (fftSplit xs).ret.1 xs (fun j => 2 * j)
    (fun j (h : j < 2 ^ d) => by simp only [pow_succ]; omega)
    (fun j h => fftSplit_ret_even xs ⟨j, h⟩) k

private theorem fftSplit_dft_odd (d : Nat) (root : ℂ)
    (xs : Vector ℂ (2 ^ (d + 1))) (k : Nat) :
    dftSum (2 ^ d) root (fun j => (fftSplit xs).ret.2.toArray.getD j 0) k =
      dftSum (2 ^ d) root (fun j => xs.toArray.getD (2 * j + 1) 0) k :=
  dftSum_getD_reindex root (fftSplit xs).ret.2 xs (fun j => 2 * j + 1)
    (fun j (h : j < 2 ^ d) => by simp only [pow_succ]; omega)
    (fun j h => fftSplit_ret_odd xs ⟨j, h⟩) k

/-- **Correctness of the radix-two FFT.** For every natural number $d$, every primitive $2^d$-th
root of unity $\omega \in \mathbb{C}$, every vector $x = (x_0, \dots, x_{2^d - 1})$ in
$\mathbb{C}^{2^d}$ and every $k < 2^d$, the $k$-th entry of the radix-two FFT of $x$ with root
$\omega$ equals the discrete Fourier sum $\sum_{j=0}^{2^d - 1} \omega^{jk} x_j$. -/
theorem fft_correct (d : Nat) (omega : ℂ) (hroot : IsPrimitiveRoot omega (2 ^ d))
    (xs : Vector ℂ (2 ^ d)) (k : Fin (2 ^ d)) :
    (fft d omega xs).ret[k.val] =
      dftSum (2 ^ d) omega (fun j => xs.toArray.getD j 0) k.val := by
  induction d generalizing omega with
  | zero =>
      rw [fft_ret_zero]
      simp [dftSum]
  | succ d ih =>
      have hsquare : IsPrimitiveRoot (omega * omega) (2 ^ d) := by
        have hsq : IsPrimitiveRoot (omega ^ 2) (2 ^ d) :=
          IsPrimitiveRoot.pow (pow_pos (by decide) _) hroot
            (by rw [pow_succ, Nat.mul_comm])
        simpa only [pow_two] using hsq
      have hpow : omega ^ (2 * 2 ^ d) = 1 := by
        simpa only [pow_succ, Nat.mul_comm] using hroot.pow_eq_one
      have hhalf : omega ^ (2 ^ d) = -1 := by
        have h : IsPrimitiveRoot (omega ^ (2 ^ d)) 2 :=
          IsPrimitiveRoot.pow (pow_pos (by decide) _) hroot (pow_succ 2 d)
        exact IsPrimitiveRoot.eq_neg_one_of_two_right h
      have he (i : Fin (2 ^ d)) :
          (fft d (omega * omega) (fftSplit xs).ret.1).ret[i.val] =
            dftSum (2 ^ d) (omega * omega) (fun j => xs.toArray.getD (2 * j) 0) i.val := by
        calc
          _ = dftSum (2 ^ d) (omega * omega)
                (fun j => (fftSplit xs).ret.1.toArray.getD j 0) i.val :=
            ih (omega * omega) hsquare (fftSplit xs).ret.1 i
          _ = _ := fftSplit_dft_even d (omega * omega) xs i.val
      have ho (i : Fin (2 ^ d)) :
          (fft d (omega * omega) (fftSplit xs).ret.2).ret[i.val] =
            dftSum (2 ^ d) (omega * omega) (fun j => xs.toArray.getD (2 * j + 1) 0) i.val := by
        calc
          _ = dftSum (2 ^ d) (omega * omega)
                (fun j => (fftSplit xs).ret.2.toArray.getD j 0) i.val :=
            ih (omega * omega) hsquare (fftSplit xs).ret.2 i
          _ = _ := fftSplit_dft_odd d (omega * omega) xs i.val
      by_cases hk : k.val < 2 ^ d
      · let i : Fin (2 ^ d) := ⟨k.val, hk⟩
        have hct := cooley_tukey (2 ^ d) omega hpow (fun j => xs.toArray.getD j 0) k.val
        rw [Nat.mul_comm 2 (2 ^ d)] at hct
        simp only [pow_two, Nat.mod_eq_of_lt hk] at hct
        rw [fft_ret_succ_low d omega xs i, he i, ho i]
        exact hct.symm
      · have hi : k.val - 2 ^ d < 2 ^ d := by
          have h := k.isLt
          simp only [pow_succ] at h
          omega
        let i : Fin (2 ^ d) := ⟨k.val - 2 ^ d, hi⟩
        have hki : k.val = i.val + 2 ^ d := by dsimp [i]; omega
        have hmod : (i.val + 2 ^ d) % (2 ^ d) = i.val := by
          simp [Nat.mod_eq_of_lt i.isLt]
        have hct := cooley_tukey (2 ^ d) omega hpow
          (fun j => xs.toArray.getD j 0) (i.val + 2 ^ d)
        rw [Nat.mul_comm 2 (2 ^ d)] at hct
        simp only [pow_two, hmod, pow_add, hhalf, mul_neg_one, neg_mul] at hct
        have hret := fft_ret_succ_high d omega xs i
        simp only [he i, ho i, sub_eq_add_neg] at hret
        simpa only [hki, pow_succ] using hret.trans hct.symm

end Cslib.Algorithms.Lean.TimeM
