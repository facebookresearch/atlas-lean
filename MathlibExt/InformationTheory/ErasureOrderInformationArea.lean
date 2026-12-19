/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Bit ambiguity averaged over erasure patterns

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.4(2)–(4), pp. 160–161. Vadhan asks about ordinary minimum weight, dimension and
systematic coordinate projections. The incremental ambiguity criterion and area identity are
derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ErasureOrderInformationArea
open Finset Submodule Module
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable [DecidableEq I]

/-- **Visible column space.** Encode a linear functional by its values on a family of generator
columns over a field. For the finite set of revealed coordinates, form the subspace spanned by
the corresponding columns. Zero or repeated columns are permitted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.4(2)–(4), pp. 160–161. Problem 5.4 asks about systematic encodings. The
visible-span formulation for arbitrary observation patterns is given here. -/
noncomputable def seen (g : I → V) (S : Finset I) := span K (g '' (S : Set I))

/-- **Extrinsic ambiguity.** A symbol is ambiguous given the revealed coordinate set if two
linear functionals over the field coincide on every revealed column but disagree at the tested
column. This definition asks about all codewords, not just a chosen transmitted message.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.4(2)–(4), pp. 160–161. The source concerns linear codes and systematic
projection. The ambiguity predicate for an erasure pattern is defined here. -/
def Ambiguous (g : I → V) (S : Finset I) (i : I) := ∃ a b : Module.Dual K V,
  (∀ j ∈ S, a (g j) = b (g j)) ∧ a (g i) ≠ b (g i)

omit [FiniteDimensional K V] [DecidableEq I] in
/-- **Ambiguity is equivalent to a missing span direction.** Over a field, the value of a
linear functional at the tested column is undetermined by the revealed columns exactly when
the tested column lies outside their span. In that case a functional vanishing on the visible
space supplies the second word; no injectivity assumption on the encoder is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.4(2)–(4), pp. 160–161. The exercise asks for the existence of systematic
coordinates, not the criterion for every revealed set. That criterion is proved here. -/
theorem criterion (g : I → V) (S : Finset I) (i : I) :
    Ambiguous (K := K) g S i ↔ g i ∉ seen (K := K) g S := by
  constructor
  · rintro ⟨a,b,h,ne⟩ hi; apply ne; apply sub_eq_zero.mp
    have inc : seen (K := K) g S ≤ (a-b).ker := by
      apply span_le.mpr; rintro _ ⟨j,hj,rfl⟩; exact sub_eq_zero.mpr (h j hj)
    exact inc hi
  · intro h; obtain ⟨f,nz,inc⟩ := Submodule.exists_le_ker_of_notMem h
    exact ⟨f,0,fun j hj ↦ inc (subset_span ⟨j,hj,rfl⟩),nz⟩

open Classical in
/-- **Exact rank increment on revealing one coordinate.** Let $g$ be a family of generator
columns in a finite-dimensional space over a field, $S$ a finite revealed set and $i$ a
coordinate. The rank of the columns indexed by $S\cup\{i\}$ is the rank of the columns
indexed by $S$, plus one if $g_i$ lies outside the span of the columns indexed by $S$ (by
`criterion`, exactly when symbol $i$ is ambiguous given $S$), and plus zero otherwise. So a
zero column, or a copy of a column already revealed, adds zero, while the first revealed copy
of a nonzero column outside the current span adds one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.4(2)–(4), pp. 160–161. The exact one-symbol rank increment is derived here; it is
not stated in Problem 5.4. -/
theorem increment (g : I → V) (S : Finset I) (i : I) :
    let old := seen (K := K) g S
    finrank K (seen (K := K) g (insert i S)) = finrank K old +
      (if g i ∈ old then 0 else 1) := by
  classical
  intro U
  have ins : seen (K := K) g (insert i S) = (K ∙ g i) ⊔ U := by
    simp only [seen,coe_insert,Set.image_insert_eq,span_insert,U]
  rw [ins]; split_ifs with h
  · rw [sup_eq_right.mpr (span_le.mpr (Set.singleton_subset_iff.mpr h)),add_zero]
  · have nz : g i ≠ 0 := fun e ↦ h (e ▸ U.zero_mem)
    have mem : g i ∈ (K ∙ g i) ⊔ U := Submodule.mem_sup_left (subset_span (Set.mem_singleton ..))
    have lt : U < (K ∙ g i) ⊔ U := lt_of_le_of_ne le_sup_right (fun e ↦ h (e ▸ mem))
    have r := Submodule.finrank_lt_finrank_of_lt lt
    have j := (K ∙ g i).finrank_sup_add_finrank_inf_eq U
    rw [finrank_span_singleton nz] at j; omega

open Classical in
/-- **Information gained along an erasure order.** Starting with an arbitrary finite revealed
set, examine the remaining coordinates in the supplied order. Count the symbols that were
ambiguous just before revelation. Repeated visits are harmless.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.4(2)–(4), pp. 160–161. The source asks about systematic encoding. The ordered
cost below measures arbitrary successive revelations. -/
noncomputable def gain (g : I → V) (S : Finset I) : List I → ℕ
  | [] => 0
  | i::L => (if g i ∈ seen (K := K) g S then 0 else 1) + gain g (insert i S) L

/-- **Order-independent total ambiguity.** For generator columns in a finite-dimensional
space over a field, the number of ambiguous revelations equals the final visible rank minus
the initial visible rank. In particular, starting empty and visiting all columns yields the
rank of the code's generator columns for every order, not just on average. Individual
positions can contribute in one order and not another.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.4(2)–(4), pp. 160–161. The coordinate-projection exercise motivates the setting;
the exact per-order area identity is proved here. -/
theorem area (g : I → V) (S : Finset I) (L : List I) :
    finrank K (seen (K := K) g S) + gain (K := K) g S L =
      finrank K (seen (K := K) g (S ∪ L.toFinset)) := by
  induction L generalizing S with
  | nil =>
    have e : S ∪ ([] : List I).toFinset = S := by ext j; simp
    rw [gain,Nat.add_zero,e]
  | cons i L ih =>
    have e : insert i S ∪ L.toFinset = S ∪ (i::L).toFinset := by ext j; simp
    rw [gain,← Nat.add_assoc,← increment,ih,e]


open Classical in
/-- **Area across reveal levels.** Let $g$ be $n$ generator columns in a finite-dimensional
space over a field, let $o_r$, for $r$ in a finite index set, be orders (permutations) of the
$n$ coordinates, and let $p_r$ be rational weights with $\sum_r p_r=1$; the weights need not
be nonnegative. For each zero-based level $j<n$, reveal the $j$ coordinates
$o_r(0),\dots,o_r(j-1)$ preceding the target $o_r(j)$ (the target itself is not revealed),
and let $a_j$ be the total weight of the $r$ for which symbol $o_r(j)$ is ambiguous given
them. Then $a_0+\dots+a_{n-1}$ equals the rank of all $n$ columns. When the weights are
nonnegative, $a_j$ is the probability that the target at level $j$ is ambiguous; for instance,
for the uniform distribution on all orders and $n>0$, the sum of these probabilities is the
rank and their mean is the rank divided by $n$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.4(2)–(4), pp. 160–161. The source asks about a systematic projection. The
identity for arbitrary distributions on revelation orders is proved here. -/
theorem levels {n : ℕ} {R : Type*} [Fintype R] (p : R → ℚ) (hp : ∑ r, p r = 1)
    (g : Fin n → V) (o : R → Equiv.Perm (Fin n)) :
    (∑ j : Fin n, ∑ r, if Ambiguous (K := K) g ((List.ofFn (o r)).take j.val).toFinset (o r j)
      then p r else 0) = (finrank K (seen (K := K) g univ) : ℚ) := by
  classical
  rw [sum_comm]; calc
    _ = ∑ r, p r * (finrank K (seen (K := K) g univ) : ℚ) := by
      apply sum_congr rfl; intro r _
      let L := List.ofFn (o r); let W := fun j ↦ (L.take j).toFinset
      let d := fun j ↦ (finrank K (seen (K := K) g (W j)) : ℚ)
      have diff (j : Fin n) : (if Ambiguous (K := K) g (W j) (o r j) then p r else 0) =
          p r * (d (j.val+1) - d j.val) := by
        have hj : j.val < L.length := by simp [L]
        have ins : W (j.val+1) = insert (o r j) (W j.val) := by
          dsimp [W]; rw [List.take_succ_eq_append_getElem hj,List.toFinset_append]
          ext x; simp [L]
        have H := increment (K := K) g (W j.val) (o r j)
        dsimp only [d]; rw [ins]
        by_cases h : g (o r j) ∈ seen (K := K) g (W j.val)
        · simp only [h,ite_true,Nat.add_zero] at H; simp [criterion,h,H]
        · simp only [h,ite_false] at H; simp [criterion,h,H]
      change (∑ j : Fin n, if Ambiguous (K := K) g (W j) (o r j) then p r else 0) = _
      simp_rw [diff]
      rw [← mul_sum,Fin.sum_univ_eq_sum_range (fun j ↦ d (j+1)-d j) n, sum_range_sub]
      have all : W n = univ := by
        ext x; simp [W,L,List.take_of_length_le, (o r).surjective x]
      have emp : W 0 = ∅ := by simp [W]
      have zero : seen (K := K) g (∅ : Finset (Fin n)) = ⊥ := by
        apply bot_unique; apply span_le.mpr; rintro _ ⟨x,hx,rfl⟩
        exact False.elim (notMem_empty x hx)
      dsimp only [d]; rw [all,emp,zero]; simp
    _ = _ := by rw [← sum_mul,hp,one_mul]

end MathlibExt.InformationTheory.ErasureOrderInformationArea
