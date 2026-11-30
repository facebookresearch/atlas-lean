/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Fourier.FFT.Cost
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# Ring operations of the radix-two FFT executor

The executor `fft` charges one unit for each scalar ring operation and one for each array
element read or write, so its exact charge `fft_time_add_one`, $(7d + 1) \cdot 2^d - 1$ on
$n = 2^d$ entries, is not a count of ring operations. `fftR` runs the same recursion and returns
the same vector (`fftR_ret`, for every commutative ring and every root, with no root condition),
but charges only the ring additions, subtractions and multiplications that `fft` performs.

Main results, for every $d$, every $\omega$ and every input vector:

* `fftR_time_add_one`: `fft` performs exactly $(2d + 1) \cdot 2^d - 1$ ring operations, stated as
  `+ 1 = (2 * d + 1) * 2 ^ d` to avoid truncated subtraction;
* `fft_time_eq_fftR_time_add`: the rest of the charge of `fft`, its array reads and writes, is
  exactly $5d \cdot 2^d$;
* `fftR_time_le_fft_time` and `fftR_time_le`: the ring operations are at most the charge of
  `fft`, and at most $3 \cdot 2^d \cdot d$, an $O(n \log n)$ bound that also holds at $d = 0$.

The exact count is a property of this executor, not a theorem about FFTs in general: it forms
each twiddle product once, advances a running twiddle after every butterfly (the last advance
of each pass included), and squares the root once per call. The sources that the executor
follows give only the $O(n \log n)$ bound: MIT 6.046J Spring 2015 Lecture 3 (page 4) solves
$T(n) = 2T(n/2) + O(n)$, and Sedgewick and Wayne's FFT.java (commit 7bb62c32, lines 7 and 69)
states that it runs in $O(n \log n)$ time. `fftR_time_le` is that bound for ring operations.

## Cost model

Size: $d$, for an input of $n = 2^d$ entries. Charged, one unit each: every ring addition,
subtraction and multiplication that `fft` performs. These are the squaring $\omega \cdot \omega$
of the root in each call with $d \ge 1$, and four operations in each butterfly: the twiddle
product $t = w r_k$, the sum $q_k + t$, the difference $q_k - t$ and the twiddle advance
$w \omega$. Free: array element reads and writes (and hence the even/odd split and the zero
output vector), the constants $0$ and $1$, loop control and binding. In the cost model of `fft`
the free steps are its other charges: four per pair of the split, one per output entry, and two
reads and two writes per butterfly.
-/

@[expose] public section

set_option autoImplicit false
universe u

namespace Cslib.Algorithms.Lean.TimeM

variable {R : Type u} [CommRing R]

/-- **Ring operations of one FFT butterfly.** For a commutative ring $R$, an element
$\omega \in R$, vectors $q, r \in R^m$, a state $(w, y)$ with $w \in R$ and $y \in R^{2m}$, and an
index $k < m$, this step returns the state that the FFT butterfly at $k$ returns, $(w \omega, y')$,
where $y'$ is obtained from $y$ by setting entry $k$ to $q_k + t$ and entry $k + m$ to $q_k - t$
for $t = w r_k$, at a time cost of $4$: the ring operations $w r_k$, $q_k + t$, $q_k - t$ and
$w \omega$. -/
def fftButterflyR {m : Nat} (omega : R) (q r : Vector R m)
    (state : R × Vector R (m * 2)) (k : Fin m) :
    TimeM Nat (R × Vector R (m * 2)) :=
  let (w, out) := state
  let a := q[k.val]
  let b := r[k.val]
  let t := w * b
  let low := out.set k.val (a + t) (by have hk := k.isLt; omega)
  let both := low.set (k.val + m) (a - t) (by have hk := k.isLt; omega)
  ⟨(w * omega, both), 4⟩

/-- **Ring operations of the FFT butterfly pass.** For a commutative ring $R$, an element
$\omega \in R$ and vectors $q, r \in R^m$ and $y \in R^{2m}$, this pass starts from the state
$(1, y)$, applies the ring-operation butterfly with $\omega$, $q$ and $r$ at the indices
$k = 0, 1, \dots, m - 1$ in increasing order, and returns the final state; its time cost is the
sum of the costs of these $m$ butterflies. -/
def fftButterfliesR {m : Nat} (omega : R) (q r : Vector R m)
    (out : Vector R (m * 2)) : TimeM Nat (R × Vector R (m * 2)) :=
  (List.finRange m).foldlM (fftButterflyR omega q r) (1, out)

/-- **Ring operations of the radix-two FFT.** For a commutative ring $R$, a natural number $d$,
an element $\omega \in R$ and a vector $x \in R^{2^d}$, this is the radix-two FFT of $x$ with root
$\omega$, run by the same recursion as `fft` but charging only ring operations. For $d = 0$ it
returns $x$ at cost $0$. For $d + 1$ it takes the even- and odd-indexed subvectors
$e, o \in R^{2^d}$ that the FFT split returns (cost $0$), computes $\omega^2$ as
$\omega \cdot \omega$ (cost $1$), computes these transforms $q$ of $e$ and $r$ of $o$ with root
$\omega^2$, and returns the vector part of the result of the ring-operation butterfly pass with
$\omega$, $q$ and $r$ on the zero vector of length $2^{d+1}$ (cost $0$ for the zero vector). Its
time cost is the sum of the costs of all these steps. -/
def fftR : (d : Nat) → R → Vector R (2 ^ d) → TimeM Nat (Vector R (2 ^ d))
  | 0, _, xs => pure xs
  | d + 1, omega, xs => do
      let halves := (fftSplit xs).ret
      let square ← (⟨omega * omega, 1⟩ : TimeM Nat R)
      let q ← fftR d square halves.1
      let r ← fftR d square halves.2
      let combined ← fftButterfliesR omega q r (Vector.replicate (2 ^ d * 2) 0)
      pure combined.2

private theorem fftR_ret_bind {α β : Type u} (m : TimeM Nat α)
    (f : α → TimeM Nat β) : (m >>= f).ret = (f m.ret).ret := rfl

private theorem fftButterflyR_ret_eq {m : Nat} (omega : R)
    (q r : Vector R m) (state : R × Vector R (m * 2)) (k : Fin m) :
    (fftButterflyR omega q r state k).ret
      = (fftButterfly omega q r state k).ret := by
  rcases state with ⟨w, out⟩
  rfl

private theorem fftButterfliesR_ret {m : Nat} (omega : R)
    (q r : Vector R m) (out : Vector R (m * 2)) :
    (fftButterfliesR omega q r out).ret
      = (fftButterflies omega q r out).ret := by
  have agree : ∀ (l : List (Fin m)) (state : R × Vector R (m * 2)),
      (l.foldlM (fftButterflyR omega q r) state).ret
        = (l.foldlM (fftButterfly omega q r) state).ret := by
    intro l
    induction l with
    | nil => intro state; rfl
    | cons k l ih =>
        intro state
        simp only [List.foldlM_cons, fftR_ret_bind]
        rw [fftButterflyR_ret_eq]
        exact ih _
  unfold fftButterfliesR fftButterflies
  exact agree (List.finRange m) (1, out)

/-- **The ring-operation FFT returns the vector of the FFT.** Let $R$ be a commutative ring. For
every natural number $d$, every $\omega \in R$ and every vector $x \in R^{2^d}$, the vector
returned by the ring-operation FFT of $x$ with root $\omega$ equals the vector returned by the
radix-two FFT of $x$ with root $\omega$. No condition on $\omega$ is needed. -/
theorem fftR_ret (d : Nat) (omega : R) (xs : Vector R (2 ^ d)) :
    (fftR d omega xs).ret = (fft d omega xs).ret := by
  induction d generalizing omega with
  | zero => rfl
  | succ d ih =>
      have hq := ih (omega * omega) (fftSplit xs).ret.1
      have hr := ih (omega * omega) (fftSplit xs).ret.2
      simp only [fftR, fft, fftR_ret_bind]
      rw [hq, hr, fftButterfliesR_ret]

private theorem fftButterflyR_time {m : Nat} (omega : R) (q r : Vector R m)
    (state : R × Vector R (m * 2)) (k : Fin m) :
    (fftButterflyR omega q r state k).time = 4 := by
  rcases state with ⟨w, out⟩
  simp [fftButterflyR]

private theorem fftButterfliesR_fold_time {m : Nat} (omega : R) (q r : Vector R m)
    (indices : List (Fin m)) (state : R × Vector R (m * 2)) :
    (indices.foldlM (fftButterflyR omega q r) state).time = 4 * indices.length := by
  induction indices generalizing state with
  | nil => simp
  | cons k indices ih =>
      simp only [List.foldlM_cons, time_bind, fftButterflyR_time, ih, List.length_cons]
      omega

private theorem fftButterfliesR_time {m : Nat} (omega : R) (q r : Vector R m)
    (out : Vector R (m * 2)) :
    (fftButterfliesR omega q r out).time = 4 * m := by
  simpa only [fftButterfliesR, List.length_finRange] using
    fftButterfliesR_fold_time omega q r (List.finRange m) (1, out)

/-- **Exact ring-operation count of the radix-two FFT.** Let $R$ be a commutative ring. For every
natural number $d$, every $\omega \in R$ and every vector $x \in R^{2^d}$, the radix-two FFT of
$x$ with root $\omega$ performs $C$ ring additions, subtractions and multiplications, where
$C + 1 = (2d + 1) \cdot 2^d$; that is, $C = (2d + 1) \cdot 2^d - 1$: the $2^d - 1$ squarings of
the root, and four operations in each of the $d \cdot 2^d / 2$ butterflies, the last twiddle
advance of each butterfly pass included. This is a count for this executor, not for every
FFT. -/
theorem fftR_time_add_one (d : Nat) (omega : R) (xs : Vector R (2 ^ d)) :
    (fftR d omega xs).time + 1 = (2 * d + 1) * 2 ^ d := by
  induction d generalizing omega with
  | zero => simp [fftR]
  | succ d ih =>
      have hq := ih (omega * omega) (fftSplit xs).ret.1
      have hr := ih (omega * omega) (fftSplit xs).ret.2
      simp only [fftR, time_bind, time_pure, fftButterfliesR_time, Nat.pow_succ]
      nlinarith [hq, hr]

/-- **The charge of the FFT is its ring operations plus $5d \cdot 2^d$.** Let $R$ be a
commutative ring. For every natural number $d$, every $\omega \in R$ and every vector
$x \in R^{2^d}$, the charge of the radix-two FFT of $x$ with root $\omega$ equals its number of
ring operations plus $5d \cdot 2^d$. In the cost model of the FFT this remainder is its array
element reads and writes: on each of the $d$ recursion levels, $2 \cdot 2^d$ in the even/odd
splits, $2^d$ in the zero output vectors and $2 \cdot 2^d$ in the butterflies. -/
theorem fft_time_eq_fftR_time_add (d : Nat) (omega : R) (xs : Vector R (2 ^ d)) :
    (fft d omega xs).time = (fftR d omega xs).time + 5 * d * 2 ^ d := by
  have h1 := fft_time_add_one d omega xs
  have h2 := fftR_time_add_one d omega xs
  nlinarith [h1, h2]

/-- **The ring operations of the FFT are at most its charge.** Let $R$ be a commutative ring. For
every natural number $d$, every $\omega \in R$ and every vector $x \in R^{2^d}$, the number of ring
operations of the radix-two FFT of $x$ with root $\omega$ is at most its charge, which also counts
its array element reads and writes. -/
theorem fftR_time_le_fft_time (d : Nat) (omega : R) (xs : Vector R (2 ^ d)) :
    (fftR d omega xs).time ≤ (fft d omega xs).time := by
  have h := fft_time_eq_fftR_time_add d omega xs
  omega

/-- **Ring-operation bound for the radix-two FFT.** Let $R$ be a commutative ring. For every
natural number $d$, every $\omega \in R$ and every vector $x \in R^{2^d}$, the radix-two FFT of
$x$ with root $\omega$ performs at most $3 \cdot 2^d \cdot d$ ring operations, that is,
$O(n \log n)$ on $n = 2^d$ entries; at $d = 0$ it performs none. -/
theorem fftR_time_le (d : Nat) (omega : R) (xs : Vector R (2 ^ d)) :
    (fftR d omega xs).time ≤ 3 * 2 ^ d * d := by
  by_cases hd : d = 0
  · subst d
    simp [fftR]
  · have hd1 : 1 ≤ d := by omega
    have hmul := Nat.mul_le_mul_right (2 ^ d) hd1
    nlinarith [fftR_time_add_one d omega xs, hmul]

end Cslib.Algorithms.Lean.TimeM
