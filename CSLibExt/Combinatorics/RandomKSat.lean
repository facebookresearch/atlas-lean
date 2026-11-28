/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat

@[expose] public section

/-!
# Random k-SAT

A proper `k`-clause on `n` Boolean variables specifies a sign at exactly `k` distinct
variables. A formula consists of `m` ordered clauses, allowing repetitions. A single
assignment must agree with at least one specified sign in every clause. When `k ≤ n`,
the uniform law on formulas draws clauses independently: each draw chooses a uniform
`k`-element subset and then independent fair signs on it. Satisfiability probability is
the real ratio of the satisfiable count to the total count. It is `1` for `m = 0` and
`0` for `n < k` and `0 < m`, by totalized division. At `k = 3` we use the canonical
3-SAT probability, which has the same ratio via a satisfaction-preserving bijection.

## References

- OpenAI, [FixedClauseThreshold.lean, lines 5–12 and 21–40](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/FixedClauseThreshold.lean#L5-L40), definitions of the finite model and `properSATProbability`.
- OpenAI, [SATComputability.lean, lines 7–26](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SATComputability.lean#L7-L26), the same model used at clause size three.
- `CSLibExt.Combinatorics.RandomThreeSat`: `Clause`, `clauseSat`, `clauseEquiv`, and `satProb`
  for the canonical normalized representation and its counting law.
-/

namespace Cslib.Combinatorics.RandomKSat

open Finset CSLibExt.Combinatorics

/-- **Proper $k$-clause.** A function on the $n$ variables with a Boolean sign (`some`)
at exactly $k$ variables and no literal (`none`) at all other variables. -/
abbrev ProperClause (n k : ℕ) :=
  {c : Fin n → Option Bool // (univ.filter (fun i => (c i).isSome)).card = k}

/-- **Ordered proper-clause formula.** An ordered $m$-tuple of proper $k$-clauses on $n$
variables, with repetitions allowed. -/
abbrev Formula (n k m : ℕ) := Fin m → ProperClause n k

/-- **Satisfaction of a proper clause.** The assignment agrees with at least one of the signs
specified by the clause. In particular an empty clause is never satisfied. -/
def clauseSat {n k : ℕ} (a : Fin n → Bool) (c : ProperClause n k) : Prop :=
  ∃ i, c.val i = some (a i)

instance {n k : ℕ} (a : Fin n → Bool) : DecidablePred (clauseSat (k := k) a) :=
  fun c => inferInstanceAs (Decidable (∃ i, c.val i = some (a i)))

/-- **Satisfiable proper-clause formula.** There is one assignment that satisfies every clause
of the formula. The empty formula is satisfiable. -/
def Satisfiable {n k m : ℕ} (F : Formula n k m) : Prop :=
  ∃ a : Fin n → Bool, ∀ j, clauseSat a (F j)

instance {n k m : ℕ} : DecidablePred (Satisfiable (n := n) (k := k) (m := m)) :=
  fun F => inferInstanceAs (Decidable (∃ a : Fin n → Bool, ∀ j, clauseSat a (F j)))

/-- **Proper clauses as signed supports.** A proper $k$-clause on $n$ variables corresponds
bijectively to its $k$-element support and a Boolean sign on each member. Every support has
$2^k$ sign functions, so a uniform clause first chooses its support uniformly and then chooses
independent fair signs on it when $k ≤ n$. -/
def clauseEquiv (n k : ℕ) :
    ProperClause n k ≃ Σ s : {s : Finset (Fin n) // s.card = k}, ↥s.val → Bool :=
  let options (s : Finset (Fin n)) (q : s → Bool) : Fin n → Option Bool :=
    fun i => if hi : i ∈ s then some (q ⟨i, hi⟩) else none
  have support_options (s : Finset (Fin n)) (q : s → Bool) :
      univ.filter (fun i => (options s q i).isSome) = s := by
    ext i
    by_cases hi : i ∈ s <;> simp [options, hi]
  { toFun := fun c => ⟨⟨univ.filter (fun i => (c.val i).isSome), c.property⟩,
      fun i => (c.val i.val).get (mem_filter.mp i.property).2⟩
    invFun := fun sq => ⟨options sq.1.val sq.2, by rw [support_options]; exact sq.1.property⟩
    left_inv := by
      intro c
      apply Subtype.ext
      funext i
      cases hi : c.val i <;> simp [options, hi]
    right_inv := by
      rintro ⟨⟨s, hs⟩, q⟩
      have h := support_options s q
      refine Sigma.ext (Subtype.ext h) (Function.hfunext (congrArg (fun t : Finset (Fin n) =>
        (t : Type _)) h) ?_)
      have val_eq {s t : Finset (Fin n)} (hst : s = t) {i : s} {j : t}
          (hij : HEq i j) : i.val = j.val := by
        subst t
        exact congrArg Subtype.val (eq_of_heq hij)
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      have hij' : i = j := val_eq h hij
      subst j
      exact heq_of_eq (by simp [options, hj]) }

/-- **Satisfaction in the signed-support representation.** An assignment satisfies a proper
clause exactly when its value at some member of the support equals that member's sign. -/
theorem clauseSat_iff_exists_sign {n k : ℕ} (a : Fin n → Bool) (c : ProperClause n k) :
    clauseSat a c ↔
      ∃ i : ((clauseEquiv n k c).1.val : Type _), a i.val = (clauseEquiv n k c).2 i := by
  change (∃ i, c.val i = some (a i)) ↔
    ∃ i : ↥(univ.filter (fun i => (c.val i).isSome)),
      a i.val = (c.val i.val).get (mem_filter.mp i.property).2
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨⟨i, mem_filter.mpr ⟨mem_univ _, by simp [hi]⟩⟩, ?_⟩
    simp [hi]
  · rintro ⟨⟨i, hi⟩, h⟩
    have hc := (mem_filter.mp hi).2
    cases hci : c.val i with
    | none => simp [hci] at hc
    | some b =>
      refine ⟨i, ?_⟩
      simpa [hci, eq_comm] using h

/-- **Proper-clause satisfiability probability.** For natural numbers $n$, $k$ and $m$,
$p(n,k,m)$ is the real quotient of the number of satisfiable ordered $m$-tuples of proper
$k$-clauses on $n$ variables by the total number of such tuples. A formula is satisfiable
if one assignment agrees with at least one specified sign in every clause. For $k ≤ n$, the
uniform counting law draws each of the $m$ clauses independently with replacement, each by a
uniform $k$-element support followed by independent fair signs. The quotient is $1$ for
$m = 0$ (even if $n < k$), and is $0$ if $n < k$ and $m > 0$, since division by zero is
zero. At $k = 3$ the definition uses `RandomThreeSat.satProb`: the same ratio under the
bijection that extends the signs by false off the chosen support.

Source: OpenAI, [FixedClauseThreshold.lean, `properSATProbability`, lines 37–40](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/FixedClauseThreshold.lean#L37-L40). -/
noncomputable def properSatProb (n k m : ℕ) : ℝ :=
  if k = 3 then RandomThreeSat.satProb n m
  else (Fintype.card {F : Formula n k m // Satisfiable F} : ℝ) / (Fintype.card (Formula n k m) : ℝ)

/-- **Specialization to random 3-SAT.** At clause size three the proper-clause probability
is the canonical random 3-SAT probability, including the empty formula and empty ensemble. -/
theorem properSatProb_three (n m : ℕ) : properSatProb n 3 m = RandomThreeSat.satProb n m := by
  simp [properSatProb]

/-- **Counting formula for proper-clause satisfiability.** For every $n,k,m$, the probability is
the real ratio of the satisfiable count to the total formula count. At size three the
signed-support equivalence identifies the two sample spaces and preserves satisfaction. -/
theorem properSatProb_eq_card_ratio (n k m : ℕ) :
    properSatProb n k m =
      (Fintype.card {F : Formula n k m // Satisfiable F} : ℝ) /
        (Fintype.card (Formula n k m) : ℝ) := by
  by_cases hk : k = 3
  · subst k
    rw [properSatProb_three, RandomThreeSat.satProb_eq_card_ratio_signs]
    let e := Equiv.piCongrRight (fun _ : Fin m => clauseEquiv n 3)
    rw [Fintype.card_congr e]
    dsimp only
    congr 2
    symm
    exact Fintype.card_congr (e.subtypeEquiv fun F => by
      change Satisfiable F ↔ ∃ a : Fin n → Bool, ∀ j : Fin m,
        ∃ i : (clauseEquiv n 3 (F j)).1.val, a i.val = (clauseEquiv n 3 (F j)).2 i
      simp only [Satisfiable, clauseSat_iff_exists_sign])
  · simp [properSatProb, hk]

/-- **No clauses.** The only ordered formula with zero clauses is satisfiable, so its probability
is one for every variable count and clause size. -/
@[simp] theorem properSatProb_zero (n k : ℕ) : properSatProb n k 0 = 1 := by
  let F₀ : Formula n k 0 := Fin.elim0
  have hAll : Fintype.card (Formula n k 0) = 1 := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_zero]
  have hSat : Fintype.card {F : Formula n k 0 // Satisfiable F} = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨F₀, fun _ => false, fun j => j.elim0⟩, ?_⟩
    intro F
    exact Subtype.ext (funext fun j => j.elim0)
  rw [properSatProb_eq_card_ratio, hAll, hSat]
  simp

/-- **Too few variables for a positive clause count.** If $n < k$ and $m > 0$, there are no
ordered formulas, and their totalized satisfiability probability is zero. -/
theorem properSatProb_eq_zero_of_lt {n k m : ℕ} (hn : n < k) (hm : 0 < m) :
    properSatProb n k m = 0 := by
  have hEmpty : IsEmpty (Formula n k m) := ⟨fun F => by
    have h := card_filter_le (s := (univ : Finset (Fin n)))
      (p := fun i => ((F ⟨0, hm⟩).val i).isSome)
    rw [(F ⟨0, hm⟩).property, card_univ, Fintype.card_fin] at h
    exact (not_le_of_gt hn) h⟩
  simp only [properSatProb_eq_card_ratio, Fintype.card_eq_zero_iff.mpr hEmpty, Nat.cast_zero,
    div_zero]

end Cslib.Combinatorics.RandomKSat
