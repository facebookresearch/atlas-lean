/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import MathlibExt.Combinatorics.Words.RegularSequence
import Mathlib.Data.Nat.Digits.Lemmas

/-! # Linear representations of `k`-regular sequences

A linear representation of a sequence `f : ℕ → R` in base `k` is a row vector `v`, a column
vector `w` and square matrices `M₀, …, M_{k-1}` over `R` with `f n = v M_{n₀} ⋯ M_{n_{s-1}} w`
for every `n`, where `n_{s-1} ⋯ n₀` is the standard base-`k` expansion of `n`. `Nat.digits k n`
lists these digits least significant first, so the product runs along that list; it is empty for
`n = 0`, where the product is the identity matrix.

Every `k`-regular sequence over a commutative ring has a linear representation, and over a
Noetherian commutative ring every sequence with a linear representation is `k`-regular. Over a
field both directions hold, and `k`-regularity also says that the span of the `k`-kernel is
finite-dimensional.

## Main declarations

* `MetaMathlibExt.kDigitMatrixProd`: the product `M_{n₀} ⋯ M_{n_{s-1}}`.
* `MetaMathlibExt.HasKLinearRepresentation`: having a linear representation in base `k`.
* `MetaMathlibExt.isKRegularSequenceOver_iff_finiteDimensional`
* `MetaMathlibExt.isKRegularSequenceOver_iff_hasKLinearRepresentation`

Source: Daniel Krenn and Jeffrey Shallit, *Decidability and $k$-regular sequences*, Theoretical
Computer Science 907 (2022), 34–44, Section 1.4, <https://doi.org/10.1016/j.tcs.2022.01.018>,
which recalls linear representations of $k$-regular sequences from Theorem 2.2 of Jean-Paul
Allouche and Jeffrey Shallit, *The ring of $k$-regular sequences*, Theoretical Computer Science 98
(1992), 163–197.
-/

namespace MetaMathlibExt

@[expose] public section

open Matrix

variable {R : Type*}

/-- **Digit-matrix product along a base-$k$ expansion.** Let $k$ and $r$ be natural numbers,
let $M_0, \dots, M_{k-1}$ be $r \times r$ matrices over a semiring $R$, indexed by the digits
$0 \le d < k$, and let $n$ be a natural number whose standard base-$k$ expansion, without
leading zeros, is $n = n_{s-1} \cdots n_1 n_0$. This is the product
$M_{n_0} M_{n_1} \cdots M_{n_{s-1}}$, with the least significant digit on the left. For $n = 0$
the expansion is empty and the product is the identity matrix. The digits are those of
`Nat.digits k n`, which lists them least significant first. For $k \ge 2$ every such digit is
less than $k$; a digit $d \ge k$, which occurs only for $k \le 1$, contributes the identity
matrix. -/
def kDigitMatrixProd [Semiring R] {r : ℕ} (k : ℕ) (M : Fin k → Matrix (Fin r) (Fin r) R)
    (n : ℕ) : Matrix (Fin r) (Fin r) R :=
  ((Nat.digits k n).map fun d => if h : d < k then M ⟨d, h⟩ else 1).prod

/-- **The digit-matrix product of zero is the identity.** For all natural numbers $k$ and $r$
and every family of $r \times r$ matrices $M_0, \dots, M_{k-1}$ over a semiring, the
digit-matrix product of $n = 0$, whose base-$k$ expansion is empty, is the identity matrix. -/
@[simp]
theorem kDigitMatrixProd_zero [Semiring R] {r : ℕ} (k : ℕ)
    (M : Fin k → Matrix (Fin r) (Fin r) R) : kDigitMatrixProd k M 0 = 1 := by
  simp [kDigitMatrixProd]

/-- **Peeling off the least significant digit.** Let $k \ge 2$ and let $M_0, \dots, M_{k-1}$
be $r \times r$ matrices over a semiring. For every natural number $n \ne 0$, the digit-matrix
product of $n$ is $M_{n \bmod k}$ times the digit-matrix product of $\lfloor n / k \rfloor$. -/
theorem kDigitMatrixProd_of_ne_zero [Semiring R] {r k : ℕ} (hk : 2 ≤ k)
    (M : Fin k → Matrix (Fin r) (Fin r) R) {n : ℕ} (hn : n ≠ 0) :
    kDigitMatrixProd k M n =
      M ⟨n % k, Nat.mod_lt n (by omega)⟩ * kDigitMatrixProd k M (n / k) := by
  unfold kDigitMatrixProd
  rw [Nat.digits_eq_cons_digits_div (by omega) hn, List.map_cons, List.prod_cons,
    dite_eq_left (Nat.mod_lt n (by omega))]

/-- **Digit-matrix product of a kernel index.** Let $k \ge 2$ and let $M_0, \dots, M_{k-1}$ be
$r \times r$ matrices over a semiring. Let $e$, $i$ and $n$ be natural numbers with $i < k^e$
and $n \ne 0$, and let $\ell$ be the number of base-$k$ digits of $i$. Then the digit-matrix
product of $k^e n + i$ is the digit-matrix product of $i$, times $M_0^{e - \ell}$, times the
digit-matrix product of $n$: the base-$k$ expansion of $k^e n + i$ is that of $n$ followed by
the $e$-digit expansion of $i$ padded with leading zeros. -/
theorem kDigitMatrixProd_pow_mul_add [Semiring R] {r k : ℕ} (hk : 2 ≤ k)
    (M : Fin k → Matrix (Fin r) (Fin r) R) {e i n : ℕ} (hi : i < k ^ e) (hn : n ≠ 0) :
    kDigitMatrixProd k M (k ^ e * n + i) =
      kDigitMatrixProd k M i * M ⟨0, by omega⟩ ^ (e - (Nat.digits k i).length) *
        kDigitMatrixProd k M n := by
  have hlen : (Nat.digits k i).length ≤ e := (Nat.digits_length_le_iff (by omega) i).2 hi
  have hdig := Nat.digits_append_zeroes_append_digits (b := k)
    (k := e - (Nat.digits k i).length) (m := n) (n := i) (by omega) (Nat.pos_of_ne_zero hn)
  rw [Nat.add_sub_cancel' hlen] at hdig
  unfold kDigitMatrixProd
  rw [add_comm (k ^ e * n), ← hdig, List.map_append, List.map_append, List.prod_append,
    List.prod_append, List.map_replicate, List.prod_replicate, dite_eq_left (by omega : 0 < k)]

/-- **Linear representation of a sequence in base $k$.** Let $k$ be a natural number and $R$ a
semiring. A sequence $f : \mathbb{N} \to R$ has a linear representation in base $k$ if $k \ge 2$
and there are a natural number $r$, a $1 \times r$ row vector $v$, an $r \times 1$ column vector
$w$ and $r \times r$ matrices $M_0, \dots, M_{k-1}$, all with entries in $R$, such that
$f(n) = v M_{n_0} M_{n_1} \cdots M_{n_{s-1}} w$
for every natural number $n$, where $n_{s-1} \cdots n_1 n_0$ is the standard base-$k$
expansion of $n$, without leading zeros (`Nat.digits k n`, least significant digit first). For
$n = 0$ the expansion is empty, the product of matrices is the identity matrix, and
$f(0) = v w$. In Lean the vectors are `Fin r → R`, and $v P w$ is `v ⬝ᵥ (P *ᵥ w)`.

Source: Daniel Krenn and Jeffrey Shallit, *Decidability and $k$-regular sequences*, Theoretical
Computer Science 907 (2022), 34–44, Section 1.4, <https://doi.org/10.1016/j.tcs.2022.01.018>. -/
def HasKLinearRepresentation [Semiring R] (k : ℕ) (f : ℕ → R) : Prop :=
  2 ≤ k ∧ ∃ (r : ℕ) (v w : Fin r → R) (M : Fin k → Matrix (Fin r) (Fin r) R),
    ∀ n, f n = v ⬝ᵥ (kDigitMatrixProd k M n *ᵥ w)

/-- **The span of the $k$-kernel is closed under decimation.** Let $k$ be a natural number, $R$
a semiring and $f, g : \mathbb{N} \to R$ sequences. If $g$ lies in the $R$-span of the
$k$-kernel of $f$ and $d < k$, then the sequence $n \mapsto g(kn + d)$ also lies in that span. -/
theorem decimate_mem_span_kKernel [Semiring R] {k : ℕ} {f g : ℕ → R}
    (hg : g ∈ Submodule.span R (kKernel k f)) {d : ℕ} (hd : d < k) :
    (fun n => g (k * n + d)) ∈ Submodule.span R (kKernel k f) := by
  have hmap : (Submodule.span R (kKernel k f)).map (LinearMap.funLeft R R fun n => k * n + d) ≤
      Submodule.span R (kKernel k f) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    exact Submodule.subset_span (chr_kernel_lam_mem hb hd)
  exact hmap (Submodule.mem_map_of_mem hg)

/-- **$k$-regular sequences have linear representations.** Let $R$ be a commutative ring, $k$ a
natural number and $f : \mathbb{N} \to R$ a sequence. If $f$ is $k$-regular over $R$, then $f$
has a linear representation in base $k$: there are $r$, a row vector $v$, a column vector $w$
and $r \times r$ matrices $M_0, \dots, M_{k-1}$ over $R$ with
$f(n) = v M_{n_0} \cdots M_{n_{s-1}} w$ for every $n$, where $n_{s-1} \cdots n_0$ is the
standard base-$k$ expansion of $n$.

Source: Daniel Krenn and Jeffrey Shallit, *Decidability and $k$-regular sequences*, Theoretical
Computer Science 907 (2022), 34–44, Section 1.4, which recalls linear representations from
Theorem 2.2 of Allouche and Shallit, *The ring of $k$-regular sequences* (1992). -/
theorem IsKRegularSequenceOver.hasKLinearRepresentation [CommRing R] {k : ℕ} {f : ℕ → R}
    (h : IsKRegularSequenceOver k f) : HasKLinearRepresentation k f := by
  obtain ⟨hk, hfg⟩ := h
  obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hfg
  have hcoord : ∀ {x : ℕ → R}, x ∈ Submodule.span R (kKernel k f) →
      ∃ c : Fin r → R, ∑ i, c i • g i = x := fun hx =>
    (Submodule.mem_span_range_iff_exists_fun R).1 (hg ▸ hx)
  have hgk : ∀ j, g j ∈ Submodule.span R (kKernel k f) := fun j =>
    hg ▸ Submodule.subset_span (Set.mem_range_self j)
  choose c hc using fun (d : Fin k) (j : Fin r) =>
    hcoord (decimate_mem_span_kKernel (hgk j) d.isLt)
  obtain ⟨a, ha⟩ := hcoord (Submodule.subset_span (chr_self_mem_kernel f))
  have hstep : ∀ (d : Fin k) (n : ℕ),
      (fun j => g j (k * n + d)) = Matrix.of (c d) *ᵥ fun j => g j n := by
    intro d n
    funext j
    have hj := congrFun (hc d j) n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    simp only [mulVec, dotProduct, of_apply, hj]
  have hall : ∀ n, (fun j => g j n) =
      kDigitMatrixProd k (fun d => Matrix.of (c d)) n *ᵥ fun j => g j 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [kDigitMatrixProd_of_ne_zero hk _ hn.ne', ← mulVec_mulVec,
          ← ih (n / k) (Nat.div_lt_self hn (by omega)), ← hstep]
        simp only [Nat.div_add_mod]
  refine ⟨hk, r, a, fun j => g j 0, fun d => Matrix.of (c d), fun n => ?_⟩
  rw [← hall n, ← ha]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct]

/-- **A linear representation bounds the span of the $k$-kernel.** Let $R$ be a ring, $k$ a
natural number and $f : \mathbb{N} \to R$ a sequence with a linear representation in base $k$.
Then the $R$-span of the $k$-kernel of $f$ is contained in a finitely generated $R$-submodule of
the sequences. -/
theorem HasKLinearRepresentation.exists_fg_ge_span_kKernel [Ring R] {k : ℕ} {f : ℕ → R}
    (h : HasKLinearRepresentation k f) :
    ∃ W : Submodule R (ℕ → R), W.FG ∧ Submodule.span R (kKernel k f) ≤ W := by
  obtain ⟨hk, r, v, w, M, hf⟩ := h
  -- The witness is spanned by the coordinate sequences of the digit matrix product applied to `w`,
  -- together with the indicator of zero for the empty digit expansion.
  let H : Fin r → ℕ → R := fun j n => (kDigitMatrixProd k M n *ᵥ w) j
  let δ : ℕ → R := fun n => if n = 0 then 1 else 0
  refine ⟨Submodule.span R (insert δ (Set.range H)),
    Submodule.fg_span ((Set.finite_range H).insert δ), Submodule.span_le.2 ?_⟩
  rintro _ ⟨e, i, hi, rfl⟩
  let u : Fin r → R :=
    v ᵥ* (kDigitMatrixProd k M i * M ⟨0, by omega⟩ ^ (e - (Nat.digits k i).length))
  have hx : (fun n => f (k ^ e * n + i)) =
      ∑ j, u j • H j + (f i - ∑ j, u j * H j 0) • δ := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [δ]
    · have hδ : δ n = 0 := ite_eq_right hn.ne'
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hδ, mul_zero,
        add_zero]
      rw [hf, kDigitMatrixProd_pow_mul_add hk M hi hn.ne', ← mulVec_mulVec, dotProduct_mulVec]
      rfl
  rw [SetLike.mem_coe, hx]
  refine add_mem (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
    (Submodule.smul_mem _ _ ?_)
  · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self j))
  · exact Submodule.subset_span (Set.mem_insert _ _)

/-- **Sequences with linear representations are $k$-regular over a Noetherian ring.** Let $R$
be a Noetherian commutative ring, $k$ a natural number and $f : \mathbb{N} \to R$ a sequence.
If $f$ has a linear representation in base $k$, then $f$ is $k$-regular over $R$.

Source: Daniel Krenn and Jeffrey Shallit, *Decidability and $k$-regular sequences*, Theoretical
Computer Science 907 (2022), 34–44, Section 1.4, which recalls linear representations from
Theorem 2.2 of Allouche and Shallit, *The ring of $k$-regular sequences* (1992). -/
theorem HasKLinearRepresentation.isKRegularSequenceOver [CommRing R] [IsNoetherianRing R]
    {k : ℕ} {f : ℕ → R} (h : HasKLinearRepresentation k f) : IsKRegularSequenceOver k f := by
  obtain ⟨W, hW, hle⟩ := h.exists_fg_ge_span_kKernel
  exact ⟨h.1, hW.of_le hle⟩

/-- **$k$-regularity over a field is finite dimensionality of the kernel span.** Let $K$ be a
field, $k$ a natural number and $f : \mathbb{N} \to K$ a sequence. Then $f$ is $k$-regular
over $K$ if and only if $k \ge 2$ and the $K$-subspace of the sequences spanned by the
$k$-kernel of $f$ is finite-dimensional.

Source: Daniel Krenn and Jeffrey Shallit, *Decidability and $k$-regular sequences*, Theoretical
Computer Science 907 (2022), 34–44, Section 1, for the $k$-kernel; the equivalence holds because
a subspace of a vector space is finitely generated exactly when it is finite-dimensional. -/
theorem isKRegularSequenceOver_iff_finiteDimensional {K : Type*} [Field K] {k : ℕ}
    {f : ℕ → K} :
    IsKRegularSequenceOver k f ↔
      2 ≤ k ∧ FiniteDimensional K (Submodule.span K (kKernel k f)) :=
  Iff.rfl.and (Submodule.fg_iff_finiteDimensional _)

/-- **$k$-regularity over a field is having a linear representation.** Let $K$ be a field, $k$
a natural number and $f : \mathbb{N} \to K$ a sequence. Then $f$ is $k$-regular over $K$ if and
only if $k \ge 2$ and there are a natural number $r$, a $1 \times r$ row vector $v$, an
$r \times 1$ column vector $w$ and $r \times r$ matrices $M_0, \dots, M_{k-1}$ over $K$ such
that $f(n) = v M_{n_0} M_{n_1} \cdots M_{n_{s-1}} w$ for every natural number $n$, where
$n_{s-1} \cdots n_1 n_0$ is the standard base-$k$ expansion of $n$, without leading zeros; for
$n = 0$ the expansion is empty and the product of matrices is the identity matrix.

Source: Daniel Krenn and Jeffrey Shallit, *Decidability and $k$-regular sequences*, Theoretical
Computer Science 907 (2022), 34–44, Section 1.4, which recalls linear representations from
Theorem 2.2 of Allouche and Shallit, *The ring of $k$-regular sequences* (1992). -/
theorem isKRegularSequenceOver_iff_hasKLinearRepresentation {K : Type*} [Field K] {k : ℕ}
    {f : ℕ → K} : IsKRegularSequenceOver k f ↔ HasKLinearRepresentation k f :=
  ⟨IsKRegularSequenceOver.hasKLinearRepresentation,
    HasKLinearRepresentation.isKRegularSequenceOver⟩

end

end MetaMathlibExt
