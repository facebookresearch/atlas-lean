/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.FoldedReedSolomon
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# Constant blocks from folding at the order of the multiplier

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.3(1)–(2), pp. 366–367, asks for a shifted
equation with at least $q^{k/r}$ low-degree solutions, and for transfer of efficient list
decoding at equal length and rate. The exact $q^{\lfloor k/r\rfloor+1}$ count for $f(\gamma
X)=f(X)$ and the constant-block reduction for aligned degree bounds are proved here, without a
decoder running-time bound.
-/

namespace Cslib.CodingTheory.FoldedReedSolomon

open Polynomial Finset

variable {F : Type*} [Field F] {r N : ℕ}

/-- **Fixed polynomials for a multiplicative shift.** Let $F$ be a field and let the nonzero
field element $γ$ have exact multiplicative order $r>0$. A polynomial $f$ satisfies the
formal identity $f(γX)=f(X)$ exactly when $f=g(X^r)$ for some polynomial $g$ over $F$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.3(1), p. 366 (asks for a lower bound over a finite
field; the fixed-polynomial characterisation over an arbitrary field is proved here). -/
public theorem fixed_iff_comp_X_pow {γ : F} (hγ : IsPrimitiveRoot γ r) (hr : 0 < r) (f : F[X]) :
    f.comp (C γ * X) = f ↔ ∃ g : F[X], f = g.comp (X ^ r) := by
  constructor
  · intro he
    refine ⟨contract r f, ?_⟩
    change f = expand F r (contract r f)
    ext n
    rw [coeff_expand hr, coeff_contract hr.ne']
    split_ifs with hd
    · rw [Nat.div_mul_cancel hd]
    · by_contra hn
      apply hd
      apply hγ.dvd_of_pow_eq_one
      apply mul_left_cancel₀ hn
      simpa only [comp_C_mul_X_coeff, mul_one] using congrArg (fun p : F[X] ↦ p.coeff n) he
  · rintro ⟨g, rfl⟩
    simp only [comp_assoc, pow_comp, X_comp, mul_pow, ← C_pow, hγ.pow_eq_one, C_1, one_mul]

private lemma degree_lt_succ (g : F[X]) (k : ℕ) : g.degree < (k + 1 : ℕ) ↔ g.natDegree ≤ k := by
  by_cases hz : g = 0
  · simp [hz]
  · rw [← natDegree_lt_iff_degree_lt hz]; omega

/-- **Exact number of fixed messages.** For a finite field $F$ of size $q$, a field element
$γ$ of exact order $r>0$, and a natural degree bound $k$, exactly $q^{\lfloor k/r\rfloor+1}$
polynomials of degree at most $k$ satisfy $f(γX)=f(X)$, counting the zero polynomial.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.3(1), p. 366 (asks for a lower bound for a suitable
equation; the exact count for this particular equation is proved here).
-/
public theorem card_fixed_polynomials [Fintype F] {γ : F} (hγ : IsPrimitiveRoot γ r)
    (hr : 0 < r) (k : ℕ) :
    Nat.card {f : F[X] // f.natDegree ≤ k ∧ f.comp (C γ * X) = f} =
      Fintype.card F ^ (k / r + 1) := by
  rw [← Nat.card_eq_fintype_card]
  let A := {f : F[X] // f.natDegree ≤ k ∧ f.comp (C γ * X) = f}
  let φ (g : degreeLT F (k / r + 1)) : A := ⟨expand F r g.val, by
    rw [natDegree_expand]
    exact (Nat.le_div_iff_mul_le hr).mp ((degree_lt_succ _ _).mp (mem_degreeLT.mp g.property)),
    (fixed_iff_comp_X_pow hγ hr _).mpr ⟨g.val, rfl⟩⟩
  have hi : Function.Injective φ := fun _ _ h ↦
    Subtype.ext (expand_injective hr (congrArg Subtype.val h))
  have hs : Function.Surjective φ := by
    rintro ⟨f, hf, he⟩
    obtain ⟨g, hg⟩ := (fixed_iff_comp_X_pow hγ hr f).mp he
    change f = expand F r g at hg
    rw [hg, natDegree_expand] at hf
    exact ⟨⟨g, mem_degreeLT.mpr ((degree_lt_succ _ _).mpr ((Nat.le_div_iff_mul_le hr).mpr hf))⟩,
      Subtype.ext hg.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ ⟨hi, hs⟩), Nat.card_congr (degreeLTEquiv F _).toEquiv,
    Nat.card_fun, Nat.card_fin]

/-- **Representatives for the full folding grid.** Over a finite field $F$ of size $q$, let
$γ$ be a unit of exact positive order $r$. For $N=\lfloor\max\{q-1,0\}/r\rfloor$, there are
$N$ unit representatives $a_i$ whose $r$-th powers are distinct. The grid $(i,j)↦γ^j a_i$
for $i<N$, $j<r$ is a bijection onto all nonzero field elements.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.3(2), p. 367 (uses a full-length folded code over a
finite field; the coset-grid bijection is proved here). -/
public theorem exists_coset_grid [Finite F] (γ : Fˣ) (hγ : IsPrimitiveRoot γ r) (hr : 0 < r) :
    let n := (Nat.card F - 1) / r
    ∃ a : Fin n → Fˣ, Function.Injective (fun i ↦ (a i : F) ^ r) ∧
      Function.Bijective (fun ij : Fin n × Fin r ↦ γ ^ ij.2.val * a ij.1) := by
  classical
  intro n
  let : NeZero r := ⟨hr.ne'⟩
  let P : Fˣ →* Fˣ := powMonoidHom r
  have hk : P.ker = Subgroup.zpowers γ := by
    rw [hγ.zpowers_eq]; ext u; exact (mem_rootsOfUnity r u).symm
  have hcard := Subgroup.card_ker_mul_card_range P
  rw [hk, Nat.card_zpowers, ← hγ.eq_orderOf] at hcard
  have hc : Nat.card P.range = n := by
    change Nat.card P.range = (Nat.card F - 1) / r
    rw [← Nat.card_units, ← hcard, Nat.mul_div_cancel_left _ hr]
  let e := ((Finite.equivFin P.range).trans (finCongr hc)).symm
  choose a ha using fun i : Fin n ↦ P.rangeRestrict_surjective (e i)
  have hp (i) : a i ^ r = (e i).val := congrArg Subtype.val (ha i)
  have hi : Function.Injective (fun i ↦ (a i : F) ^ r) := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    rw [← hp, ← hp]
    exact Units.ext hij
  refine ⟨a, hi, Function.Injective.bijective_of_nat_card_le ?_ ?_⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ he
    have pow_grid (i : Fin n) (j : Fin r) : (γ ^ j.val * a i) ^ r = a i ^ r := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hγ.pow_eq_one, one_pow, one_mul]
    have hj := congrArg (fun u : Fˣ ↦ u ^ r) he
    change (γ ^ j.val * a i) ^ r = (γ ^ j'.val * a i') ^ r at hj
    rw [pow_grid, pow_grid] at hj
    obtain rfl : i = i' := hi (congrArg Units.val hj)
    exact Prod.ext rfl (Fin.ext (hγ.pow_inj j.isLt j'.isLt (mul_right_cancel he)))
  · rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, ← hc, mul_comm, hcard]

/-- **Constant-block Reed–Solomon subcode.** Let $F$ be a field with decidable equality, $r>0$,
and $γ$ a unit of order $r$. Choose $N$ unit block starts $a_i$ and a natural number $m$.
Repeating a scalar symbol $r$ times preserves Hamming distance in the block alphabet. It embeds
ordinary Reed–Solomon words of polynomial degree below $m$ at points $a_i^r$ into the folded
code of degree below $mr$ at the starts $a_i$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.3(2), p. 367 (asks about transfer of efficient list
decoding; the constant-block inclusion and distance equality are proved here). -/
public theorem constantBlock_subcode [DecidableEq F] (γ : Fˣ) (hγ : IsPrimitiveRoot γ r)
    (hr : 0 < r) (a : Fin N → Fˣ) (m : ℕ) :
    (∀ u v : Fin N → F, hammingDist (fun i (_ : Fin r) ↦ u i) (fun i _ ↦ v i) = hammingDist u v) ∧
    ∀ w ∈ ReedSolomon.code (fun i ↦ (a i : F) ^ r) m,
      (fun i (_ : Fin r) ↦ w i) ∈ foldedLinearCode γ a r (m * r) := by
  refine ⟨fun u v ↦ hammingDist_comp (fun _ (x : F) (_ : Fin r) ↦ x)
    (fun _ _ _ he ↦ congrFun he ⟨0, hr⟩), ?_⟩
  rintro _ hw
  obtain ⟨g, hg, rfl⟩ := ReedSolomon.mem_code.mp hw
  apply mem_foldedLinearCode.mpr
  refine ⟨expand F r g, ?_, ?_⟩
  · by_cases hz : g = 0
    · rw [hz, map_zero, degree_zero]; exact WithBot.bot_lt_coe _
    · rw [← natDegree_lt_iff_degree_lt ((expand_ne_zero hr).mpr hz), natDegree_expand]
      exact Nat.mul_lt_mul_of_pos_right ((natDegree_lt_iff_degree_lt hz).mpr hg) hr
  · funext i j
    rw [foldedEncode_apply, expand_eval, Units.val_mul, Units.val_pow_eq_pow_val, mul_pow,
      ← pow_mul, Nat.mul_comm j.val, pow_mul, (IsPrimitiveRoot.coe_units_iff.mpr hγ).pow_eq_one,
      one_pow, one_mul]
    rfl

/-- **Rate on distinct multiplicative cosets.** Over a field $F$, let $γ$ be a unit and choose $N$
unit starts $a_i$ with distinct $r$-th powers, where $r>0$.
Assume all products $γ^ja_i$ for $i<N$ and $j<r$ are distinct. For any $m≤N$, the ordinary
Reed–Solomon code at $a_i^r$ with degree bound $<m$ and the folded code with bound $<mr$ have
equal rates: their field dimensions divided by $N$ and $Nr$, respectively, both give $m/N$.
At $N=0$ the ratios are interpreted as zero.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.3(2), p. 367 (asks for the same rate over a finite
field; the dimension formulas for the aligned degree bounds are proved here). -/
public theorem coset_rates (γ : Fˣ) (a : Fin N → Fˣ) (hr : 0 < r)
    (ha : Function.Injective (fun i ↦ (a i : F) ^ r))
    (hg : Function.Injective (fun ij : Fin N × Fin r ↦ γ ^ ij.2.val * a ij.1)) {m : ℕ}
    (hm : m ≤ N) :
    (Module.finrank F (ReedSolomon.code (fun i ↦ (a i : F) ^ r) m) : ℚ) / N = (m : ℚ) / N ∧
      (Module.finrank F (foldedLinearCode γ a r (m * r)) : ℚ) / (N * r : ℕ) = (m : ℚ) / N := by
  classical
  have hs : Function.Injective (foldedPoints (s := r) γ a) :=
    Units.val_injective.comp (hg.comp finProdFinEquiv.symm.injective)
  rw [ReedSolomon.finrank_code ha hm, finrank_foldedLinearCode hs (Nat.mul_le_mul_right r hm)]
  simp only [true_and, Nat.cast_mul]
  exact mul_div_mul_right _ _ (by exact_mod_cast hr.ne' : (r : ℚ) ≠ 0)

/-- **Extracting an ordinary list from a folded list.** Over a field $F$ with decidable
equality, choose a unit $γ$ of order $r>0$, $N$ unit starts $a_i$ and a message bound $m$.
Suppose for each received block word a routine supplies at most $L$ candidates, including
every folded codeword of degree bound $<mr$ within $e$ block errors. For every scalar word $y$
there is a list of at most $L$ words containing exactly the degree-$<m$ Reed–Solomon words
at the points $a_i^r$ within $e$ errors of $y$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.3(2), p. 367 (asks for transfer of efficient list
decoding; this theorem transfers the error and list-size bounds without a running-time bound). -/
public theorem extract_coset_list [DecidableEq F] (γ : Fˣ) (hγ : IsPrimitiveRoot γ r) (hr : 0 < r)
    (a : Fin N → Fˣ) (m e L : ℕ) (D : (Fin N → Fin r → F) → Finset (Fin N → Fin r → F))
    (hL : ∀ y, (D y).card ≤ L) (hD : ∀ y w, w ∈ foldedLinearCode γ a r (m * r) →
      hammingDist y w ≤ e → w ∈ D y) (y : Fin N → F) :
    ∃ B : Finset (Fin N → F), B.card ≤ L ∧ ∀ w, w ∈ B ↔
      w ∈ ReedSolomon.code (fun i ↦ (a i : F) ^ r) m ∧ hammingDist y w ≤ e := by
  classical
  let rep (u : Fin N → F) (i : Fin N) (_ : Fin r) := u i
  let proj (w : Fin N → Fin r → F) (i : Fin N) := w i ⟨0, hr⟩
  let C := ReedSolomon.code (fun i ↦ (a i : F) ^ r) m
  let A := (D (rep y)).image proj
  refine ⟨A.filter (fun w ↦ w ∈ C ∧ hammingDist y w ≤ e),
    (card_filter_le ..).trans (card_image_le.trans (hL _)), fun w ↦ ?_⟩
  rw [mem_filter]
  apply and_iff_right_of_imp
  rintro ⟨hw, hd⟩
  obtain ⟨hiso, hsub⟩ := constantBlock_subcode γ hγ hr a m
  exact mem_image.mpr ⟨rep w, hD _ _ (hsub w hw) (by simpa only [rep, hiso] using hd), rfl⟩

end Cslib.CodingTheory.FoldedReedSolomon
