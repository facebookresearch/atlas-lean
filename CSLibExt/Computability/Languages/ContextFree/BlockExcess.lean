/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Reductions
public import CSLibExt.Computability.Languages.ContextFree.InterRegular
public import CSLibExt.Computability.Languages.ContextFree.Map
public import CSLibExt.Computability.Languages.ContextFree.NonClosure
import CSLibExt.Computability.Languages.Finite
import Mathlib.Computability.MyhillNerode
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.ModEq

/-! # Excess lengths in two binary blocks -/

@[expose] public section

namespace Cslib.Language

open Cslib.Decidability (unaryLang)

/-- **Two binary blocks with a prescribed excess.** For a set $S\subseteq\mathbb N$ this
language contains $0^m1^{m+k}$ for all $m\ge0$ and $k\in S$. Zero and one are `false` and
`true`, respectively; the second block can never be shorter than the first.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3, Exercise 3(m), p.
22 (PDF p. 57),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for nonregularity when the excess of the second block length is a square. This
extension to any set of natural excesses is defined here. -/
def blockExcess (S : Set ℕ) : Language Bool :=
  {w | ∃ m k : ℕ, k ∈ S ∧ w = List.replicate m false ++ List.replicate (m + k) true}

/-- **Membership of an ordered pair of blocks.** For natural numbers $m,n$ and $S\subseteq
\mathbb N$, the binary word $0^m1^n$ has permitted excess exactly when $n=m+k$ for some $k\in S$.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3, Exercise 3(m), p.
22 (PDF p. 57),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks about nonregularity for square excess. The ordered-block membership
equivalence for an arbitrary set of natural excesses is proved here. -/
theorem mem_blockExcess_iff (S : Set ℕ) (m n : ℕ) :
    List.replicate m false ++ List.replicate n true ∈ blockExcess S ↔ ∃ k ∈ S, n = m + k := by
  constructor
  · rintro ⟨p, k, hk, h⟩
    have hz : m = p := by
      simpa [List.count_append, List.count_replicate] using congrArg (List.count false) h
    have ho : n = p + k := by
      simpa [List.count_append, List.count_replicate] using congrArg (List.count true) h
    exact ⟨k, hk, hz ▸ ho⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨m, k, hk, rfl⟩

private theorem unit_word (w : List Unit) : w = List.replicate w.length () :=
  List.eq_replicate_length.mpr fun _ _ => Subsingleton.elim ..

private theorem ones_mem (S : Set ℕ) (n : ℕ) : List.replicate n true ∈ blockExcess S ↔ n ∈ S := by
  simpa using mem_blockExcess_iff S 0 n

private theorem factor_excess (S : Set ℕ) : blockExcess S = eqPowLang false true *
    Language.map (Function.const Unit true) (unaryLang S) := by
  ext w
  rw [Language.mem_mul]
  constructor
  · rintro ⟨m, k, hk, rfl⟩
    refine ⟨_, ⟨m, rfl⟩, _, ⟨List.replicate k (), ?_, rfl⟩, ?_⟩
    · change (List.replicate k ()).length ∈ S
      simpa using hk
    · simp only [List.map_replicate, Function.const_apply, List.replicate_add, List.append_assoc]
  · rintro ⟨_, ⟨m, rfl⟩, _, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨m, u.length, hu, by rw [List.map_const, List.replicate_add, List.append_assoc]⟩

/-- **Context-freeness is determined by the excess lengths.** For any $S\subseteq\mathbb N$,
the binary language $\{0^m1^{m+k}:m\ge0,\ k\in S\}$ is context-free exactly when the
one-letter language $\{1^k:k\in S\}$ is context-free. The unary alphabet is represented by `Unit`.

Source: Criterion derived here for the family extending Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 3, “Finite-State Machines”, Exercise 3(m), p. 22 (PDF p. 57),
which asks only for nonregularity with square excess. -/
theorem blockExcess_isContextFree_iff (S : Set ℕ) :
    (blockExcess S).IsContextFree ↔ (unaryLang S).IsContextFree := by
  constructor
  · intro h
    let ones := KStar.kstar ({[true]} : Language Bool)
    have hr : ones.IsRegular := IsRegular.kstar (IsRegular.singleton_word _)
    have he : Language.map (Function.const Bool ()) (blockExcess S ⊓ ones) = unaryLang S := by
      ext w
      constructor
      · rintro ⟨u, ⟨hu, hones⟩, rfl⟩
        obtain ⟨k, rfl⟩ := mem_kstar_singleton.mp hones
        change (List.map _ _).length ∈ S
        simpa only [List.length_map, List.length_replicate] using (ones_mem S k).mp hu
      · intro hw
        exact ⟨List.replicate w.length true,
          ⟨(ones_mem S _).mpr hw, mem_kstar_singleton.mpr ⟨_, rfl⟩⟩,
          by simpa only [List.map_replicate, Function.const_apply] using (unit_word w).symm⟩
    rw [← he]
    exact IsContextFree.map (IsContextFree.inf_isRegular h hr) _
  · intro h
    rw [factor_excess]
    exact IsContextFree.mul (eqPowLang_isContextFree false true) (IsContextFree.map h _)

-- Pumping an accepted length adds a step of size between one and the pumping bound.
-- Its factorial is therefore a common forward step, independent of the accepted length.
private theorem unary_step {S : Set ℕ} (h : (unaryLang S).IsContextFree) :
    ∃ p d : ℕ, 0 < d ∧ ∀ n ≥ p, n ∈ S → ∀ t : ℕ, n + t * d ∈ S := by
  obtain ⟨p, -, pump⟩ := IsContextFree.pumping h
  refine ⟨p, p.factorial, Nat.factorial_pos _, ?_⟩
  intro n hn hs t
  have hw : List.replicate n () ∈ unaryLang S := by
    change (List.replicate n ()).length ∈ S
    simpa using hs
  obtain ⟨u, v, x, y, z, he, hne, hb, hall⟩ := pump _ hw (by simpa using hn)
  let s := v.length + y.length
  have hlen := congrArg List.length he
  simp only [List.length_append, List.length_replicate] at hb hlen
  have hspos : 0 < s := by simpa [s] using List.length_pos_iff.mpr hne
  obtain ⟨q, hq⟩ := Nat.dvd_factorial hspos (show s ≤ p by dsimp [s]; omega)
  have hm := hall (t * q + 1)
  change (_ : List Unit).length ∈ S at hm
  simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate_nat]
    at hm
  convert hm using 1
  rw [hq]; dsimp [s]; rw [hlen]; ring

private theorem periodic_of_step {S : Set ℕ} {p d : ℕ} (hd : 0 < d)
    (h : ∀ n ≥ p, n ∈ S → ∀ t : ℕ, n + t * d ∈ S) :
    ∃ M : ℕ, ∀ n ≥ M, (n ∈ S ↔ n + d ∈ S) := by
  classical
  let good (r : Fin d) (n : ℕ) := p ≤ n ∧ n ∈ S ∧ n % d = r.val
  let base (r : Fin d) := if he : ∃ n, good r n then Nat.find he else 0
  let M := max p (Finset.univ.sup base)
  refine ⟨M, fun n hn => ⟨fun hmem => ?_, fun hmem => ?_⟩⟩
  · simpa using h n (le_trans (le_max_left ..) hn) hmem 1
  · let r : Fin d := ⟨n % d, Nat.mod_lt _ hd⟩
    have hpn : p ≤ n := le_trans (le_max_left ..) hn
    have he : ∃ m, good r m := ⟨n + d, by omega, hmem, Nat.add_mod_right ..⟩
    have hb : good r (base r) := by simpa [base, he] using Nat.find_spec he
    obtain ⟨hp, hs, hr⟩ := hb
    have hle : base r ≤ n := le_trans (Finset.le_sup (Finset.mem_univ r))
      (le_trans (le_max_right ..) hn)
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp (show base r ≡ n [MOD d] from hr)
    convert h _ hp hs t using 1
    rw [Nat.mul_comm, ← ht, Nat.add_sub_of_le hle]

private theorem regular_of_periodic {S : Set ℕ} {M d : ℕ} (hd : 0 < d)
    (h : ∀ n ≥ M, (n ∈ S ↔ n + d ∈ S)) : (unaryLang S).IsRegular := by
  let Q (n : ℕ) := (unaryLang S).leftQuotient (List.replicate n ())
  have step (n : ℕ) (hn : M ≤ n) : Q (n + d) = Q n := by
    ext y
    change (List.replicate (n + d) () ++ y).length ∈ S ↔ (List.replicate n () ++ y).length ∈ S
    simpa only [List.length_append, List.length_replicate, Nat.add_right_comm n d y.length]
      using (h (n + y.length) (by omega)).symm
  have cover (n : ℕ) : ∃ k < M + d, Q n = Q k := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < M + d
      · exact ⟨n, hn, rfl⟩
      obtain ⟨k, hk, he⟩ := ih (n - d) (by omega)
      exact ⟨k, hk, by simpa only [Nat.sub_add_cancel (show d ≤ n by omega)] using
        (step (n - d) (by omega)).trans he⟩
  apply Language.IsRegular.of_finite_range_leftQuotient
  apply (Set.finite_range fun k : Fin (M + d) => Q k.val).subset
  rintro _ ⟨w, rfl⟩
  obtain ⟨k, hk, he⟩ := cover w.length
  exact ⟨⟨k, hk⟩, he.symm.trans (congrArg (unaryLang S).leftQuotient (unit_word w).symm)⟩

/-- **Eventual periodicity of unary context-free lengths.** For any $S\subseteq\mathbb N$,
the one-letter language of words of lengths in $S$ is context-free exactly when there exist a
threshold $M\ge0$ and a period $d>0$ such that $n\in S\iff n+d\in S$ for every $n\ge M$.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3, Exercise 3(m), p.
22 (PDF p. 57),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The question concerns nonregularity of a binary square-excess language, not a characterization
of unary languages. The unary equivalence for arbitrary length sets is proved here. -/
theorem unaryLang_isContextFree_iff_periodic (S : Set ℕ) : (unaryLang S).IsContextFree ↔
    ∃ M d : ℕ, 0 < d ∧ ∀ n ≥ M, (n ∈ S ↔ n + d ∈ S) := by
  constructor
  · intro h
    obtain ⟨p, d, hd, hs⟩ := unary_step h
    obtain ⟨M, hM⟩ := periodic_of_step hd hs
    exact ⟨M, d, hd, hM⟩
  · rintro ⟨M, d, hd, hs⟩
    exact IsRegular.isContextFree (regular_of_periodic hd hs)

/-- **Regularity criterion for block excess.** For $S\subseteq\mathbb N$, context-freeness of
$\{0^m1^{m+k}:m\ge0,\ k\in S\}$ over the binary alphabet is equivalent to regularity of the
one-letter language whose word lengths belong to $S$.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3, Exercise 3(m), p.
22 (PDF p. 57),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for binary nonregularity for square excess. The criterion involving unary
regularity and binary context-freeness for arbitrary excess sets is proved here. -/
theorem blockExcess_isContextFree_iff_unary_regular (S : Set ℕ) :
    (blockExcess S).IsContextFree ↔ (unaryLang S).IsRegular := by
  rw [blockExcess_isContextFree_iff]
  constructor
  · intro h
    obtain ⟨M, d, hd, hs⟩ := (unaryLang_isContextFree_iff_periodic S).mp h
    exact regular_of_periodic hd hs
  · exact IsRegular.isContextFree

/-- **Square excess is not context-free.** The binary language consisting of the words
$0^m1^{m+k^2}$ for natural numbers $m,k$ cannot be generated by any context-free grammar.

Source: Strengthening of Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 3, “Finite-State Machines”, Exercise 3(m), p. 22 (PDF p. 57),
which requests only nonregularity. -/
theorem squareBlockExcess_not_isContextFree :
    ¬ (blockExcess {n | ∃ k : ℕ, n = k * k}).IsContextFree :=
  fun h => Cslib.Decidability.not_isRegular_unaryLang_squares
    ((blockExcess_isContextFree_iff_unary_regular _).mp h)

end Cslib.Language
