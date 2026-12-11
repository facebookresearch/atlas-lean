/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomon
public import Mathlib.Algebra.Order.Floor.Div
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Optimal locally recoverable evaluation codes

Reference: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
§19.5, Theorem 19.5.1 and (19.6)–(19.11), pp. 385–387.
-/

@[expose] public section

namespace CodingTheory

/-- In a finite field, take `n / (r + 1)` cosets of the subgroup of order `r + 1`.
The power map `x ↦ x ^ (r + 1)` separates the cosets and is constant on each one. -/
private theorem exists_tamoBarg_points (F : Type*) [Field F] [Fintype F] (n r : ℕ)
    (hn : r + 1 ∣ n) (hnq : n ≤ Fintype.card F - 1) (hd : r + 1 ∣ Fintype.card F - 1) :
    ∃ (α : Fin (n / (r + 1)) → Fin (r + 1) → F) (label : Fin (n / (r + 1)) → F),
      Function.Injective (Function.uncurry α) ∧ (∀ g i, α g i ≠ 0) ∧
      (∀ g i, (α g i) ^ (r + 1) = label g) ∧ Function.Injective label := by
  obtain ⟨ω, hω⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hprim : IsPrimitiveRoot (ω : F) (Fintype.card F - 1) := by
    apply IsPrimitiveRoot.coe_units_iff.mpr
    rw [← Nat.card_eq_fintype_card, ← Nat.card_units, ← orderOf_eq_card_of_forall_mem_zpowers hω]
    exact IsPrimitiveRoot.orderOf ω
  let d := r + 1
  let m := (Fintype.card F - 1) / d
  have hmd : m * d = Fintype.card F - 1 := Nat.div_mul_cancel hd
  have hb : n / d ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos r)
    rwa [Nat.div_mul_cancel hn, hmd]
  let G (g : Fin (n / d)) : Fin m := ⟨g, g.isLt.trans_le hb⟩
  let e (g : Fin (n / d)) (i : Fin d) : Fin (d * m) := finProdFinEquiv (i, G g)
  have hlt (g i) : (e g i : ℕ) < Fintype.card F - 1 := by
    simpa only [mul_comm d m, hmd] using (e g i).isLt
  refine ⟨fun g i ↦ (ω : F) ^ (e g i : ℕ), fun g ↦ (ω : F) ^ (g.val * d), ?_,
    fun g i ↦ pow_ne_zero _ ω.ne_zero, ?_, ?_⟩
  · rintro ⟨g, i⟩ ⟨h, j⟩ hij
    have he : e g i = e h j := Fin.ext (hprim.pow_inj (hlt ..) (hlt ..) hij)
    have hp : (i, G g) = (j, G h) := finProdFinEquiv.injective he
    exact Prod.ext (Fin.ext (congrArg (fun p : Fin d × Fin m ↦ p.2.val) hp)) (congrArg Prod.fst hp)
  · intro g i
    change ((ω : F) ^ (g.val + m * i.val)) ^ d = _
    rw [← pow_mul, Nat.add_mul, pow_add, Nat.mul_right_comm m i.val d, hmd,
      pow_mul (ω : F) (Fintype.card F - 1), hprim.pow_eq_one, one_pow, mul_one]
  · intro g h hgh
    have hbound (a : Fin (n / d)) : a.val * d < Fintype.card F - 1 := by
      rw [← hmd]; exact Nat.mul_lt_mul_of_pos_right (a.isLt.trans_le hb) (Nat.succ_pos r)
    exact Fin.ext
      (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos r) (hprim.pow_inj (hbound g) (hbound h) hgh))

end CodingTheory

open Polynomial

namespace TamoBarg

/-- The exponent of message coefficient `j`, skipping residue `r` modulo `r + 1`. -/
private abbrev exponent (r j : ℕ) : ℕ := j + j / r

private theorem exponent_strictMono (r : ℕ) : StrictMono (exponent r) :=
  fun _ _ h ↦ add_lt_add_of_lt_of_le h (Nat.div_le_div_right h.le)

/-- **Tamo–Barg message polynomial.** The $j$th coefficient of the message is placed at
exponent $j+\lfloor j/r\rfloor$ for $0\le j<k$, skipping exponents congruent to $r$ modulo
$r+1$ for positive $r$. For $r=0$ the convention $\lfloor j/0\rfloor=0$ places it at exponent $j$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §19.5, (19.8)–(19.10), pp. 385–386. For positive locality r the
construction skips exponents congruent to r modulo r+1. The index j+⌊j/r⌋ implements these
powers here; the r=0 branch is only a formal convention. -/
noncomputable def encode (F : Type*) [Field F] (r k : ℕ) : (Fin k → F) →ₗ[F] F[X] where
  toFun m := ∑ j : Fin k, monomial (j.val + j.val / r) (m j)
  map_add' m m' := by simp [Finset.sum_add_distrib]
  map_smul' c m := by simp [Finset.smul_sum, smul_monomial]

variable {F : Type*} [Field F] {r k : ℕ}

/-- At a retained exponent the polynomial coefficient is exactly the corresponding message. -/
@[simp] private theorem coeff_encode (m : Fin k → F) (j : Fin k) :
    (encode F r k m).coeff (exponent r j) = m j := by
  classical
  change (∑ i : Fin k, monomial (exponent r i) (m i)).coeff _ = _
  rw [finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hne : exponent r i ≠ exponent r j := fun h ↦
      hij (Fin.ext ((exponent_strictMono r).injective h))
    simp [coeff_monomial, hne]
  · simp

private theorem encode_injective (F : Type*) [Field F] (r k : ℕ) :
    Function.Injective (encode F r k) := by
  intro m m' h
  funext j
  simpa only [coeff_encode] using congrArg (fun p : F[X] ↦ p.coeff (exponent r j)) h

/-- The highest allowed degree is the last message exponent (also a bound for the zero message). -/
private theorem natDegree_encode_le (m : Fin k → F) :
    (encode F r k m).natDegree ≤ (k - 1) + (k - 1) / r := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_monomial_le _).trans
    ((exponent_strictMono r).monotone (Nat.le_pred_of_lt j.isLt))

/-- Under the rate bound, every encoded polynomial has degree strictly below the code length. -/
private theorem exponent_pred_lt_length {n : ℕ} (hk : 0 < k) (hkn : k ≤ n * r / (r + 1)) :
    (k - 1) + (k - 1) / r < n := by
  apply Nat.lt_of_mul_lt_mul_right (a := r)
  calc ((k - 1) + (k - 1) / r) * r ≤ (k - 1) * (r + 1) := by
         rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
         exact Nat.add_le_add_left (Nat.div_mul_le_self _ _) _
       _ < k * (r + 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
       _ ≤ n * r := (Nat.le_div_iff_mul_le (by omega)).mp hkn

/-- On the fiber `x ^ (r + 1) = a`, group the encoded monomials by `j % r`. -/
private noncomputable def blockPoly (r k : ℕ) (a : F) (m : Fin k → F) : F[X] :=
  ∑ j : Fin k, monomial (j.val % r) (m j * a ^ (j.val / r))

private theorem natDegree_blockPoly_lt (hr : 0 < r) (a : F) (m : Fin k → F) :
    (blockPoly r k a m).natDegree < r := by
  apply Nat.lt_of_le_pred hr
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_monomial_le _).trans (Nat.le_pred_of_lt (Nat.mod_lt _ hr))

private theorem eval_encode_eq_blockPoly (a x : F) (hx : x ^ (r + 1) = a) (m : Fin k → F) :
    (encode F r k m).eval x = (blockPoly r k a m).eval x := by
  change (∑ j : Fin k, monomial (exponent r j) (m j)).eval x = _
  rw [blockPoly, eval_finsetSum, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h : exponent r j = (r + 1) * (j.val / r) + j.val % r := by
    simp only [exponent, Nat.add_mul, Nat.one_mul]
    have := Nat.div_add_mod j.val r
    omega
  rw [eval_monomial, eval_monomial, h, pow_add, pow_mul, hx, mul_assoc]

/-- Agreement at `r` distinct points of one fiber forces agreement throughout that fiber. -/
private theorem eval_eq_of_agreeOn_block (hr : 0 < r) (a : F) (S : Finset F) (hcard : r ≤ S.card)
    (hS : ∀ z ∈ S, z ^ (r + 1) = a) (m m' : Fin k → F)
    (hEq : ∀ z ∈ S, (encode F r k m).eval z = (encode F r k m').eval z)
    (x : F) (hx : x ^ (r + 1) = a) : (encode F r k m).eval x = (encode F r k m').eval x := by
  have hpoly := eq_of_natDegree_lt_card_of_eval_eq' (blockPoly r k a m) (blockPoly r k a m') S
    (fun z hz ↦ by simpa only [eval_encode_eq_blockPoly a z (hS z hz)] using hEq z hz)
    ((max_lt (natDegree_blockPoly_lt hr a m) (natDegree_blockPoly_lt hr a m')).trans_le hcard)
  rw [eval_encode_eq_blockPoly a x hx, eval_encode_eq_blockPoly a x hx, hpoly]

end TamoBarg

open Polynomial Cslib.CodingTheory

namespace TamoBarg

variable {F : Type*} [Field F] {b r k : ℕ}

/-- **Tamo–Barg evaluation encoder.** Encode a message by evaluating its sparse polynomial
at the chosen field points, indexed by blocks and positions within each block.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, §19.5, (19.10)–(19.11), for blocks of multiplicative cosets;
evaluation at arbitrary distinct points is this definition's. -/
noncomputable def evalEncoder (k : ℕ) (α : Fin b × Fin (r + 1) → F) :
    (Fin k → F) →ₗ[F] (Fin b × Fin (r + 1) → F) where
  toFun m i := (encode F r k m).eval (α i)
  map_add' m m' := funext fun i ↦ by simp
  map_smul' c m := funext fun i ↦ by simp [smul_eq_C_mul]

/-- **Tamo–Barg evaluation code.** The code consists of all evaluations of the sparse message
polynomials on the specified blocks.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, §19.5, (19.10)–(19.11), for evaluation on multiplicative
cosets. -/
noncomputable abbrev evalCode (k : ℕ) (α : Fin b × Fin (r + 1) → F) :
    LinearCode F (Fin b × Fin (r + 1)) := (evalEncoder k α).range

variable {α : Fin b × Fin (r + 1) → F}

private theorem evalEncoder_injective (hα : Function.Injective α)
    (he : k - 1 + (k - 1) / r < b * (r + 1)) : Function.Injective (evalEncoder k α) := by
  intro m m' h
  apply encode_injective F r k
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ hα (congrFun h)
  simpa using (max_le (natDegree_encode_le m) (natDegree_encode_le m')).trans_lt he

private theorem finrank_evalCode (hα : Function.Injective α)
    (he : k - 1 + (k - 1) / r < b * (r + 1)) :
    Module.finrank F (evalCode k α) = k :=
  (LinearMap.finrank_range_of_inj (evalEncoder_injective hα he)).trans (Module.finrank_fin_fun F)

/-- Flatten the block indices using any enumeration. The flattened words belong to the existing
Reed–Solomon code of dimension parameter `e + 1`, where `e` is the highest retained exponent. -/
private theorem evalCode_le_reedSolomon {n : ℕ} (ι : Fin n ≃ Fin b × Fin (r + 1)) :
    evalCode k α ≤ (ReedSolomon.code (α ∘ ι) (k - 1 + (k - 1) / r + 1)).comap
      (LinearMap.funLeft F F ι) := by
  rintro _ ⟨m, rfl⟩
  apply ReedSolomon.mem_code.mpr
  refine ⟨encode F r k m, degree_le_natDegree.trans_lt ?_, rfl⟩
  exact_mod_cast Nat.lt_succ_of_le (natDegree_encode_le m)

/-- Any two distinct codewords have distance at least the length minus the degree bound. -/
private theorem le_hammingDist_evalCode [DecidableEq F] (hα : Function.Injective α)
    (he : k - 1 + (k - 1) / r < b * (r + 1)) {u v : Fin b × Fin (r + 1) → F}
    (hu : u ∈ evalCode k α) (hv : v ∈ evalCode k α) (hne : u ≠ v) :
    b * (r + 1) - (k - 1 + (k - 1) / r) ≤ hammingDist u v := by
  let ι : Fin (b * (r + 1)) ≃ Fin b × Fin (r + 1) := finProdFinEquiv.symm
  have huv : u ∘ ι ≠ v ∘ ι := fun h ↦ hne (funext fun i ↦ by simpa using congrFun h (ι.symm i))
  have h := LinearCode.le_minDist_iff.mp (ReedSolomon.le_minDist_code (hα.comp ι.injective))
    _ (evalCode_le_reedSolomon ι hu) _ (evalCode_le_reedSolomon ι hv) huv
  have hd : hammingDist (u ∘ ι) (v ∘ ι) = hammingDist u v := by
    simpa only [hammingDist, Finset.card_filter, Function.comp_apply] using
      ι.sum_comp (fun i ↦ if u i ≠ v i then 1 else 0)
  change ((_ : ℕ) : ℕ∞) ≤ (hammingDist (u ∘ ι) (v ∘ ι) : ℕ∞) at h
  rw [hd] at h
  have hh : b * (r + 1) - (k - 1 + (k - 1) / r + 1) + 1 ≤ hammingDist u v := by exact_mod_cast h
  omega

/-- A missing coordinate is determined by the remaining `r` coordinates of its own block. -/
private theorem recover_evalCode (hr : 0 < r) (hα : Function.Injective α) (a : Fin b → F)
    (hpow : ∀ g j, α (g, j) ^ (r + 1) = a g) {u v : Fin b × Fin (r + 1) → F}
    (hu : u ∈ evalCode k α) (hv : v ∈ evalCode k α) (g : Fin b) (j : Fin (r + 1))
    (h : ∀ j' ≠ j, u (g, j') = v (g, j')) : u (g, j) = v (g, j) := by
  classical
  obtain ⟨m, rfl⟩ := hu
  obtain ⟨m', rfl⟩ := hv
  let f : Fin (r + 1) ↪ F := ⟨fun i ↦ α (g, i), hα.comp (Prod.mk_right_injective g)⟩
  let S := (Finset.univ.erase j).map f
  apply eval_eq_of_agreeOn_block hr (a g) S (by simp [S]) _ m m' _ _ (hpow g j)
  · intro z hz
    obtain ⟨j', _, rfl⟩ := Finset.mem_map.mp hz
    exact hpow g j'
  · intro z hz
    obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hz
    exact h j' (Finset.ne_of_mem_erase hj')

end TamoBarg

namespace CodingTheory
open Finset Module

/-- `t` complete blocks and `u` positions of the next block, as an embedding. -/
private def blocksAndTail {b s t u : ℕ} (ht : t < b) (hu : u ≤ s) :
    (Fin t × Fin s ⊕ Fin u) ↪ Fin b × Fin s where
  toFun := Sum.elim (fun p ↦ (p.1.castLE ht.le, p.2)) (fun i ↦ (⟨t, ht⟩, i.castLE hu))
  inj' := by
    rintro (⟨g, i⟩ | i) (⟨h, j⟩ | j) he
    · obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
      exact congrArg Sum.inl (Prod.ext (Fin.ext (congrArg (Fin.val (n := b)) h₁)) h₂)
    · exact (g.isLt.ne (congrArg Fin.val (Prod.mk.inj he).1)).elim
    · exact (h.isLt.ne (congrArg Fin.val (Prod.mk.inj he).1.symm)).elim
    · exact congrArg Sum.inr (Fin.ext (congrArg (Fin.val (n := s)) (Prod.mk.inj he).2))

/-- If the first `r` positions of a block determine its last position, a nonzero message
can force `k - 1 + (k - 1) / r` zero positions. Injectivity of the encoder is needed only
to deduce that the resulting codeword is nonzero. The field need not be finite. -/
private theorem exists_message_many_zeros (F : Type*) [Field F] [DecidableEq F] (b r k : ℕ)
    (hr : 0 < r) (hk : 0 < k) (hkb : k ≤ b * r)
    (L : (Fin k → F) →ₗ[F] (Fin b × Fin (r + 1) → F))
    (hloc : ∀ m g, (∀ i : Fin r, L m (g, i.castSucc) = 0) → L m (g, Fin.last r) = 0) :
    ∃ m ≠ 0, k - 1 + (k - 1) / r ≤ #{z | L m z = 0} ∧
      hammingNorm (L m) ≤ b * (r + 1) - (k - 1 + (k - 1) / r) := by
  let t := (k - 1) / r
  let u := (k - 1) % r
  have ht : t < b := (Nat.div_lt_iff_lt_mul hr).2 (by omega)
  have hu : u < r := Nat.mod_lt _ hr
  have hcount : t * r + u = k - 1 := by
    simpa [t, u, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div (k - 1) r
  let S := Fin t × Fin r ⊕ Fin u
  let c := blocksAndTail ht hu.le
  let T : (Fin k → F) →ₗ[F] (S → F) :=
    LinearMap.pi fun z ↦ (LinearMap.proj (R := F) ((c z).1, (c z).2.castSucc)).comp L
  have hdim : finrank F (S → F) < finrank F (Fin k → F) := by
    simp only [Module.finrank_fintype_fun_eq_card, S, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, hcount]; omega
  obtain ⟨m, hm, hm₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
    (f := T) hdim)
  have hzero (z : S) : L m ((c z).1, (c z).2.castSucc) = 0 :=
    congrFun (LinearMap.mem_ker.mp hm) z
  let e := blocksAndTail ht (hu.le.trans (Nat.le_succ r))
  have hforced (z : Fin t × Fin (r + 1) ⊕ Fin u) : L m (e z) = 0 := by
    rcases z with ⟨g, j⟩ | i
    · refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · exact hloc m (g.castLE ht.le) fun i ↦ hzero (.inl (g, i))
      · exact hzero (.inl (g, j))
    · exact hzero (.inr i)
  have hle := Fintype.card_le_of_injective (fun z ↦ (⟨e z, hforced z⟩ : {z // L m z = 0}))
    (fun a b h ↦ e.injective (congrArg Subtype.val h))
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype] at hle
  have he : k - 1 + t ≤ #{z | L m z = 0} := by rw [Nat.mul_succ] at hle; omega
  refine ⟨m, hm₀, he, ?_⟩
  have hall : #{z | L m z = 0} + hammingNorm (L m) = b * (r + 1) := by
    simpa only [hammingNorm, card_univ, Fintype.card_prod, Fintype.card_fin] using
      univ.card_filter_add_card_filter_not (fun z ↦ L m z = 0)
  change hammingNorm (L m) ≤ b * (r + 1) - (k - 1 + t)
  omega

end CodingTheory

namespace TamoBarg
open Cslib.CodingTheory

/-- **Tamo–Barg locally recoverable code.** Over a field of size $q>n$, let $1\le r\le k$,
assume $r+1$ divides $n$ and $q-1$, and suppose $k\le nr/(r+1)$. There are distinct
evaluation points arranged in blocks of $r+1$ such that the resulting Reed–Solomon subcode
has dimension $k$ and minimum distance $n-k-\lceil k/r\rceil+2$. Each symbol is determined
by the other $r$ symbols of its block.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, §19.5, Theorem 19.5.1, (19.6)–(19.11), for the polynomial
construction; the statement with the condition $k\le nr/(r+1)$ is proved here. -/
theorem exists_optimal_lrc (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n k r : ℕ} (hr : 0 < r) (hrk : r ≤ k) (hn : r + 1 ∣ n)
    (hnq : n < Fintype.card F) (hq : r + 1 ∣ Fintype.card F - 1)
    (hk : k ≤ n / (r + 1) * r) :
    let b := n / (r + 1)
    ∃ α : Fin b × Fin (r + 1) → F, Function.Injective α ∧
      Module.finrank F (evalCode k α) = k ∧
      (evalCode k α).minDist = (↑(n + 2 - (k + k ⌈/⌉ r)) : ℕ∞) ∧
      (∀ (ι : Fin n ≃ Fin b × Fin (r + 1)), evalCode k α ≤
        (ReedSolomon.code (α ∘ ι) (k + k ⌈/⌉ r - 1)).comap (LinearMap.funLeft F F ι)) ∧
      (∀ u ∈ evalCode k α, ∀ v ∈ evalCode k α, ∀ g j,
        (∀ l ≠ j, u (g, l) = v (g, l)) → u (g, j) = v (g, j)) := by
  intro b
  have hb : b * (r + 1) = n := Nat.div_mul_cancel hn
  obtain ⟨points, label, hα, -, hf, -⟩ := CodingTheory.exists_tamoBarg_points F n r hn (by omega) hq
  let α := Function.uncurry points
  let C := evalCode k α
  let L := evalEncoder k α
  let e := k - 1 + (k - 1) / r
  have hrate : k ≤ n * r / (r + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc k * (r + 1) ≤ b * r * (r + 1) := Nat.mul_le_mul_right _ hk
         _ = n * r := by rw [Nat.mul_right_comm, hb]
  have hdeg : e < b * (r + 1) := hb ▸ exponent_pred_lt_length (by omega) hrate
  have hceil : k ⌈/⌉ r = (k - 1) / r + 1 := by
    rw [Nat.ceilDiv_eq_add_pred_div, show k + r - 1 = k - 1 + r by omega, Nat.add_div_right _ hr]
  have hd : n + 2 - (k + k ⌈/⌉ r) = b * (r + 1) - e := by dsimp [e] at *; omega
  have hRS : k + k ⌈/⌉ r - 1 = e + 1 := by dsimp [e]; omega
  have hloc {u v : Fin b × Fin (r + 1) → F} :=
    recover_evalCode (k := k) (u := u) (v := v) hr hα label hf
  refine ⟨α, hα, finrank_evalCode hα hdeg, ?_, ?_, ?_⟩
  · rw [hd]
    apply le_antisymm _ (LinearCode.le_minDist_iff.mpr fun u hu v hv huv ↦ by
      exact_mod_cast le_hammingDist_evalCode hα hdeg hu hv huv)
    have hzero : ∀ m g, (∀ i : Fin r, L m (g,i.castSucc) = 0) → L m (g,Fin.last r) = 0 := by
      intro m g h
      apply hloc (show L m ∈ C from ⟨m, rfl⟩) C.zero_mem g (Fin.last r)
      intro j hj
      obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hj
      exact h i
    obtain ⟨m, hm, -, hw⟩ := CodingTheory.exists_message_many_zeros F b r k hr (by omega) hk L hzero
    have hnz : L m ≠ 0 := fun h ↦ hm (evalEncoder_injective hα hdeg (h.trans L.map_zero.symm))
    have h := LinearCode.minDist_le (C := C) (show L m ∈ C from ⟨m, rfl⟩) C.zero_mem hnz
    rw [hammingDist_zero_right] at h
    exact h.trans (by exact_mod_cast hw)
  · rw [hRS]; exact fun ι ↦ evalCode_le_reedSolomon ι
  · exact fun u hu v hv g j ↦ hloc hu hv g j

end TamoBarg
