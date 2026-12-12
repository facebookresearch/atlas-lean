/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Negligible
public import CSLibExt.Crypto.Protocols.Commitment.SomewhereStatisticallyBindingHash
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Tests for somewhere statistically binding hashes

**A hash that binds the position its key names.** Over the alphabet `Bool`, with one-bit digests
and one-bit openings, the key `some j` makes the digest of `x` the bit `x j`; an opened value at
position `j` is checked against the digest, and one at another position against the opening.
The key `none` accepts every claim. With the key `some j` the hash is binding at `j`, and two
inputs with the same digest agree there; it is not binding at another position, where an output
wins the position-binding game, and `none` binds no position.

**Lengths.** One-bit lengths and `n * ⌈log₂ N⌉ + 1` are `poly(n, log N)`, and the length `N` is
not. So a hash whose openings are bit strings of length `N`, such as the whole input, is never an
SSB hash. The bound excludes such openings, but it does not make openings local: verification is
an arbitrary function (see below).

**A key that reveals its index.** Key generation `some i` at index `i` has correct openings and
perfect, hence statistical, binding. An adversary that reads the index off the key, at input
length `2` (for `n ≥ 1`, so within `2 ^ n`), has advantage `1`, so the key generation is not
index hiding, and not an SSB hash, for the class of all adversary families. For the class of
adversary families whose output does not depend on the key, it is an SSB hash.

**Statistical, not perfect, binding.** Key generation that outputs `none` with probability `2⁻ⁿ`
and `some i` otherwise is somewhere statistically binding, but `none` is in its support at every
security parameter. Key generation that outputs `none` with probability `1 / 2` is not somewhere
statistically binding, and under it the digests of `revealHash` do not bind statistically either.
Key generation that outputs `none` exactly at the input lengths
`N > 2 ^ n` is somewhere statistically binding: those input lengths are unconstrained.

**Brute-force verification.** With the digests of `revealHash` and empty openings, the verifier
that searches all inputs for one with the given digest rejects a wrong value at the bound
position and accepts any value elsewhere. With it, key generation `some i` is an SSB hash for the
adversary families that ignore the key, with openings of length `0`: the bound on the opening
length does not make openings local.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.Commitment.SomewhereStatisticallyBindingHash.Tests

open Cslib.Crypto.Framework

private theorem toOuterMeasure_ne_top {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≠ ⊤ :=
  (p.toOuterMeasure_apply s) ▸ p.tsum_coe_indicator_ne_top s

/-! ### A hash that binds the position its key names -/

/-- The keyed hash with local openings over `Bool` of a key `k : Option (Fin N)`, with one-bit
digests and one-bit openings; the opening of position `i` of `x` is the bit `x i`. For
`k = some j` the digest of `x` is `x j`, and `verify i u c π` checks `u = c 0` when `i = j` and
`u = π 0` otherwise; for `k = none` the digest is `false` and every claim verifies. -/
def revealHash (N : ℕ) (k : Option (Fin N)) :
    VectorCommitmentScheme N Bool (Fin 1 → Bool) (Fin 1 → Bool) where
  commit x _ := match k with
    | some j => x j
    | none => false
  prove x i _ := x i
  verify i u c π := match k with
    | some j => if i = j then u == c 0 else u == π 0
    | none => true

/-- **Correct openings**: for every key, the honest opening of every position verifies. -/
theorem revealHash_correct (N : ℕ) (k : Option (Fin N)) : (revealHash N k).Correct := by
  intro x i
  cases k with
  | none => rfl
  | some j => by_cases h : i = j <;> simp [revealHash, h]

/-- **Binding at the named position.** With the key `some j`, two valid openings of one digest at
position `j` open it to the same value. -/
theorem bindingAt_some {N : ℕ} (j : Fin N) : BindingAt (revealHash N (some j)) j := by
  intro c x x' π π' hx hx'
  simp only [revealHash, ↓reduceIte, beq_iff_eq] at hx hx'
  rw [hx, hx']

/-- **Binding of the digest at the named position.** With the key `some j`, two inputs with the
same digest agree at position `j` (`BindingAt.eq_of_commit_eq`). -/
theorem eq_of_commit_eq_some {N : ℕ} (j : Fin N) {x x' : Fin N → Bool}
    (h : (revealHash N (some j)).commit x = (revealHash N (some j)).commit x') : x j = x' j :=
  (bindingAt_some j).eq_of_commit_eq (revealHash_correct N (some j)) h

/-- **No binding at another position.** With the key `some 0` at length `2`, the digest `false`
has valid openings at position `1` to both `false` and `true`. -/
theorem not_bindingAt_some_zero_one : ¬ BindingAt (revealHash 2 (some 0)) 1 := fun h =>
  absurd (h (fun _ => false) false true (fun _ => false) (fun _ => true) (by decide) (by decide))
    (by decide)

/-- **A winning output of the position-binding game** at the position that the key `some 0` does
not bind: through `bindingAt_iff_forall_not_positionBindingWin`, some output at position `1` wins
the position-binding game against `revealHash 2 (some 0)`. -/
theorem exists_positionBindingWin_some_zero_one :
    ∃ (c : Fin 1 → Bool) (xπ xπ' : Bool × (Fin 1 → Bool)),
      PositionBindingWin (revealHash 2 (some 0)) (c, 1, xπ, xπ') := by
  have h := not_bindingAt_some_zero_one
  rw [bindingAt_iff_forall_not_positionBindingWin] at h
  simpa only [not_forall, not_not] using h

/-- **The key `none` binds no position**: every claim verifies against every digest. -/
theorem not_bindingAt_none {N : ℕ} (i : Fin N) : ¬ BindingAt (revealHash N none) i := fun h =>
  Bool.false_ne_true (h (fun _ => false) false true (fun _ => false) (fun _ => false) rfl rfl)

/-! ### Lengths -/

/-- **One-bit lengths** are `poly(n, log N)`. -/
theorem polyBoundedInLog_one : PolyBoundedInLog fun _ _ => 1 :=
  ⟨1, fun _ _ => by simp⟩

/-- **A length of `n * ⌈log₂ N⌉ + 1`** is `poly(n, log N)`, below `q(m) = m ^ 2 + 1` at
`m = n + ⌈log₂ N⌉`. -/
theorem polyBoundedInLog_mul : PolyBoundedInLog fun n N => n * Nat.clog 2 N + 1 :=
  ⟨Polynomial.X ^ 2 + 1, fun n N => by
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    nlinarith [Nat.zero_le (n * n), Nat.zero_le (Nat.clog 2 N * Nat.clog 2 N)]⟩

/-- A polynomial with natural-number coefficients is at most its value at `1` times `m ^ d` at
every `m ≥ 1`, for its degree `d`. -/
private theorem eval_le_eval_one_mul_pow (q : Polynomial ℕ) {m : ℕ} (hm : 1 ≤ m) :
    q.eval m ≤ q.eval 1 * m ^ q.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [one_pow, mul_one]
  exact Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

/-- **The input length is not `poly(n, log N)`**: no polynomial `q` satisfies
`N ≤ q(n + ⌈log₂ N⌉)` for all `n` and `N`. -/
theorem not_polyBoundedInLog_id : ¬ PolyBoundedInLog fun _ N => N := by
  rintro ⟨q, hq⟩
  have h2 : ∀ m, 2 ^ m ≤ q.eval m := fun m => by
    simpa [Nat.clog_pow 2 m (by norm_num)] using hq 0 (2 ^ m)
  obtain ⟨m, hm, hm1⟩ : ∃ m : ℕ, (m : ℝ) ^ q.natDegree / 2 ^ m < 1 / (((q.eval 1 : ℕ) : ℝ) + 1) ∧
      1 ≤ m :=
    (((tendsto_pow_const_div_const_pow_of_one_lt q.natDegree (by norm_num : (1 : ℝ) < 2)).eventually
      (gt_mem_nhds (by positivity))).and (Filter.eventually_ge_atTop 1)).exists
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hm
  have hlt : ((q.eval 1 * m ^ q.natDegree : ℕ) : ℝ) < ((2 ^ m : ℕ) : ℝ) := by
    push_cast
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) m) q.natDegree]
  exact absurd ((h2 m).trans (eval_le_eval_one_mul_pow q hm1)) (not_le.mpr (by exact_mod_cast hlt))

/-- **Whole-input openings are too long.** For every alphabet `Γ`, key generation `gen` and keyed
hash with local openings `H` whose digests are bit strings of any lengths `ℓ n N` and whose local
openings are bit strings of length `N`, as when the opening of every position is the whole input
over `Bool`, `gen` and `H` do not form an SSB hash, for any class of adversary families: the
opening length `N` is not `poly(n, log N)`. The bound excludes such openings, but not short
openings with a verifier that ignores them (`isSSBHash_bruteForceHash_revealGen_keyBlind`). -/
theorem not_isSSBHash_of_openingLength_eq {Γ : Type*} {K : ℕ → ℕ → Type*} {ℓ : ℕ → ℕ → ℕ}
    (gen : (n N : ℕ) → Fin N → PMF (K n N))
    (H : (n N : ℕ) → K n N → VectorCommitmentScheme N Γ (Fin (ℓ n N) → Bool) (Fin N → Bool))
    (R : ℕ → Type*) [∀ n, Nonempty (R n)]
    (Admissible : ((n : ℕ) → IndexHidingAdversary (K n) (R n)) → Prop) :
    ¬ IsSSBHash gen H R Admissible :=
  fun h => not_polyBoundedInLog_id h.2.1

/-! ### A key that reveals its index -/

/-- The family of `revealHash`, the same at every security parameter. -/
def revealFamily (_ N : ℕ) (k : Option (Fin N)) :
    VectorCommitmentScheme N Bool (Fin 1 → Bool) (Fin 1 → Bool) :=
  revealHash N k

/-- Key generation that outputs the key `some i` at index `i`: the key reveals the index. -/
noncomputable def revealGen (_ N : ℕ) (i : Fin N) : PMF (Option (Fin N)) :=
  PMF.pure (some i)

/-- **Correct openings** for `revealGen`. -/
theorem openingCorrect_revealGen : OpeningCorrect revealGen revealFamily :=
  fun _ N _ _ k _ => revealHash_correct N k

/-- **Perfect, hence statistical, binding** for `revealGen`: every key it outputs at an index
binds that position. -/
theorem somewhereStatisticallyBinding_revealGen :
    SomewhereStatisticallyBinding revealGen revealFamily :=
  .of_forall_mem_support fun _ _ _ i k hk => by
    rw [revealGen, PMF.mem_support_pure_iff] at hk
    subst hk
    exact bindingAt_some i

/-- The adversary that chooses the input length `1` and the indices `(0, 0)`, and outputs
`true`. -/
noncomputable def constAdversary : IndexHidingAdversary (fun N => Option (Fin N)) Unit where
  coins := PMF.pure ()
  length _ := 1
  indices _ := (0, 0)
  guess _ _ := true

/-- The adversary that chooses the input length `2` and the indices `0` and `1`, and outputs
whether the key is `some 1`. -/
noncomputable def leakAdversary : IndexHidingAdversary (fun N => Option (Fin N)) Unit where
  coins := PMF.pure ()
  length _ := 2
  indices _ := (0, 1)
  guess _ k := decide (k = some 1)

/-- The family that runs `constAdversary` at the security parameter `0`, where the input length
must be at most `2 ^ 0 = 1`, and `leakAdversary` at every other security parameter. -/
noncomputable def leakFamily (n : ℕ) : IndexHidingAdversary (fun N => Option (Fin N)) Unit :=
  if n = 0 then constAdversary else leakAdversary

/-- **`leakFamily` is within the length bound**: its input length at `n` is at most `2 ^ n`. -/
theorem leakFamily_length_le (n : ℕ) (r : Unit) : (leakFamily n).length r ≤ 2 ^ n := by
  rcases n with _ | n
  · simp [leakFamily, constAdversary]
  · simp only [leakFamily, Nat.add_one_ne_zero, ↓reduceIte, leakAdversary]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **The key reveals the index**: `leakAdversary` has index-hiding advantage `1` against
`revealGen` at every security parameter. -/
theorem indexHidingAdvantage_leakAdversary (n : ℕ) :
    indexHidingAdvantage (revealGen n) leakAdversary = 1 := by
  simp [indexHidingAdvantage, indexHidingExp, leakAdversary, revealGen, advantage, PMF.pure_map]

/-- **`revealGen` is not index hiding** for the class of all adversary families with one coin
value: the advantage of `leakFamily` is `1` at every security parameter `n ≥ 1`. -/
theorem not_indexHiding_revealGen : ¬ IndexHiding revealGen (fun _ => Unit) fun _ => True := by
  intro h
  obtain ⟨N₀, hN₀⟩ := (h leakFamily ⟨trivial, leakFamily_length_le⟩).eventually_le 1
  have hadv := hN₀ (N₀ + 2) (by omega)
  simp only [leakFamily, show N₀ + 2 ≠ 0 by omega, ↓reduceIte,
    indexHidingAdvantage_leakAdversary] at hadv
  have hpos : (0 : ℝ) < ((N₀ + 2 : ℕ) : ℝ) := by positivity
  rw [pow_one, le_div_iff₀ hpos, one_mul] at hadv
  have : (2 : ℝ) ≤ ((N₀ + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ N₀ + 2)
  linarith

/-- **Not an SSB hash for all adversary families**, since index hiding fails. -/
theorem not_isSSBHash_revealGen :
    ¬ IsSSBHash revealGen revealFamily (fun _ => Unit) fun _ => True :=
  fun h => not_indexHiding_revealGen h.2.2.2.1

/-- The adversary families, with one coin value, whose output bit does not depend on the key. -/
def KeyBlind (A : (n : ℕ) → IndexHidingAdversary (fun N => Option (Fin N)) Unit) : Prop :=
  ∀ n r k k', (A n).guess r k = (A n).guess r k'

/-- **The class `KeyBlind` meets the length bound**: it holds the family of `constAdversary`,
whose input length `1` is at most `2 ^ n`. -/
theorem keyBlind_constAdversary :
    KeyBlind (fun _ => constAdversary) ∧ ∀ n r, constAdversary.length r ≤ 2 ^ n :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => Nat.one_le_two_pow⟩

/-- **Index hiding against adversaries that ignore the key**: such an adversary's two experiments
on `revealGen` are equal, so its advantage is `0`. -/
theorem indexHiding_revealGen_keyBlind : IndexHiding revealGen (fun _ => Unit) KeyBlind := by
  rintro A ⟨hA, -⟩
  refine negligibleAdv_zero.mono fun n => ?_
  show indexHidingAdvantage (revealGen n) (A n) ≤ 0
  have hexp :
      indexHidingExp (revealGen n) (A n) false = indexHidingExp (revealGen n) (A n) true := by
    simp only [indexHidingExp, revealGen, PMF.pure_map]
    congr 1
    funext r
    exact congrArg PMF.pure (hA n r _ _)
  rw [indexHidingAdvantage, hexp, advantage_self]

/-- **An SSB hash for the class `KeyBlind`**: `revealGen` with `revealHash` meets all five
requirements, with one-bit digests and openings. -/
theorem isSSBHash_revealGen_keyBlind :
    IsSSBHash revealGen revealFamily (fun _ => Unit) KeyBlind :=
  ⟨polyBoundedInLog_one, polyBoundedInLog_one, openingCorrect_revealGen,
    indexHiding_revealGen_keyBlind, somewhereStatisticallyBinding_revealGen⟩

/-! ### Brute-force verification -/

/-- **Brute-force verification with the key `some 0` at length `2`.** With the digests of
`revealHash` and empty openings, against the digest `false` the verifier rejects the value `true`
at the bound position `0`, as every input with digest `false` has `x 0 = false`, and accepts it
at position `1`, as the input `(false, true)` has digest `false`. -/
theorem bruteForceHash_verify_some_zero :
    (bruteForceHash (fun n N k => (revealFamily n N k).commit) 0 2 (some 0)).verify 0 true
        (fun _ => false) Fin.elim0 = false ∧
      (bruteForceHash (fun n N k => (revealFamily n N k).commit) 0 2 (some 0)).verify 1 true
        (fun _ => false) Fin.elim0 = true := by
  refine ⟨Bool.eq_false_iff.mpr fun hv => ?_,
    (bruteForceHash_verify_eq_true_iff _ _ _ _ _ _ _ _).mpr ⟨![false, true], rfl, rfl⟩⟩
  obtain ⟨x, hc, hx⟩ := (bruteForceHash_verify_eq_true_iff _ _ _ _ _ _ _ _).mp hv
  have h0 : x 0 = false := congrFun hc 0
  exact Bool.false_ne_true (h0.symm.trans hx)

/-- **An SSB hash with empty openings.** Brute-force verification over the digests of
`revealHash` (`isSSBHash_bruteForceHash`) makes `revealGen` an SSB hash for the class `KeyBlind`,
with one-bit digests and openings of length `0`. -/
theorem isSSBHash_bruteForceHash_revealGen_keyBlind :
    IsSSBHash revealGen (bruteForceHash fun n N k => (revealFamily n N k).commit)
      (fun _ => Unit) KeyBlind :=
  isSSBHash_bruteForceHash polyBoundedInLog_one indexHiding_revealGen_keyBlind
    (.of_somewhereStatisticallyBinding openingCorrect_revealGen
      somewhereStatisticallyBinding_revealGen)

/-- **Through `exists_isSSBHash_iff`**: `revealGen` is index hiding for the class `KeyBlind`, and
some keyed hash without openings, with digests of length `poly(n, log N)`, binds its digest
statistically under `revealGen`. -/
theorem exists_digest_revealGen_keyBlind :
    IndexHiding revealGen (fun _ => Unit) KeyBlind ∧
      ∃ (ℓ : ℕ → ℕ → ℕ) (h : (n N : ℕ) → Option (Fin N) → (Fin N → Bool) → (Fin (ℓ n N) → Bool)),
        PolyBoundedInLog ℓ ∧ SomewhereStatisticallyBindingDigest revealGen h :=
  exists_isSSBHash_iff.mp ⟨_, _, _, isSSBHash_revealGen_keyBlind⟩

/-! ### Statistical, not perfect, binding -/

/-- `n ↦ 1 / 2 ^ n` is negligible. -/
theorem negligibleAdv_one_div_two_pow : NegligibleAdv fun n : ℕ => (1 : ℝ) / 2 ^ n := by
  refine NegligibleAdv.of_superpolynomialDecay fun c => ?_
  refine (tendsto_pow_const_div_const_pow_of_one_lt c (by norm_num : (1 : ℝ) < 2)).congr
    fun n => ?_
  ring

/-- Key generation that outputs the key `none`, which binds no position, with probability `2⁻ⁿ`:
it draws `n` uniform bits and outputs `none` when all of them are `false`, and `some i`
otherwise. -/
noncomputable def rareGen (n N : ℕ) (i : Fin N) : PMF (Option (Fin N)) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).map fun v =>
    if v = fun _ => false then none else some i

/-- `rareGen n N i` outputs `none` with probability `1 / 2 ^ n`. -/
theorem toReal_toOuterMeasure_rareGen_none (n N : ℕ) (i : Fin N) :
    ((rareGen n N i).toOuterMeasure {none}).toReal = 1 / 2 ^ n := by
  have hpre : (fun v : Fin n → Bool => if v = fun _ => false then (none : Option (Fin N))
      else some i) ⁻¹' {none} = {fun _ => false} := by
    ext v
    by_cases hv : v = fun _ => false <;> simp [hv]
  rw [rareGen, PMF.toOuterMeasure_map_apply, hpre, PMF.toOuterMeasure_apply_singleton,
    Cslib.Probability.PMF.uniformOfFintype_apply]
  simp

/-- Every key `some j` in the support of `rareGen n N i` is `some i`. -/
theorem eq_of_some_mem_support_rareGen {n N : ℕ} {i j : Fin N}
    (h : some j ∈ (rareGen n N i).support) : j = i := by
  rw [rareGen, PMF.mem_support_map_iff] at h
  obtain ⟨v, -, hv⟩ := h
  by_cases hv' : v = fun _ => false <;> simp_all

/-- **`none` is in the support of `rareGen`** at every security parameter. -/
theorem none_mem_support_rareGen (n N : ℕ) (i : Fin N) : none ∈ (rareGen n N i).support := by
  rw [rareGen, PMF.mem_support_map_iff]
  exact ⟨fun _ => false, by simp [PMF.mem_support_iff,
    Cslib.Probability.PMF.uniformOfFintype_apply], by simp⟩

/-- **Statistical binding**: `rareGen` is somewhere statistically binding with `revealHash`; a key
generated at index `i` fails to bind position `i` only when it is `none`, with probability
`2⁻ⁿ`. -/
theorem somewhereStatisticallyBinding_rareGen :
    SomewhereStatisticallyBinding rareGen revealFamily := by
  intro N i _
  refine negligibleAdv_one_div_two_pow.mono fun n => ?_
  rw [← toReal_toOuterMeasure_rareGen_none n (N n) (i n)]
  refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_mono _ ?_)
  rintro (_ | j) ⟨hk, hsupp⟩
  · exact Set.mem_singleton _
  · obtain rfl := eq_of_some_mem_support_rareGen hsupp
    exact absurd (bindingAt_some _) hk

/-- **Not perfect binding**: the key `none` in the support of `rareGen` binds no position. -/
theorem not_forall_bindingAt_rareGen :
    ¬ ∀ n N (i : Fin N), ∀ k ∈ (rareGen n N i).support, BindingAt (revealFamily n N k) i :=
  fun h => not_bindingAt_none (0 : Fin 1) (h 0 1 0 none (none_mem_support_rareGen 0 1 0))

/-- Key generation that outputs `none` with probability `1 / 2` and `some i` otherwise. -/
noncomputable def halfGen (_ N : ℕ) (i : Fin N) : PMF (Option (Fin N)) :=
  fairCoin.map fun b => if b then none else some i

/-- **Binding that fails with probability `1 / 2`**: `halfGen` is not somewhere statistically
binding with `revealHash`. -/
theorem not_somewhereStatisticallyBinding_halfGen :
    ¬ SomewhereStatisticallyBinding halfGen revealFamily := by
  intro h
  have hhalf : ∀ n, ((halfGen n 1 0).toOuterMeasure
      {k | ¬ BindingAt (revealFamily n 1 k) 0}).toReal = 1 / 2 := by
    intro n
    have hpre : (fun b : Bool => if b then (none : Option (Fin 1)) else some 0) ⁻¹'
        {k | ¬ BindingAt (revealFamily n 1 k) 0} = {true} := by
      ext b
      cases b
      · simpa [revealFamily] using bindingAt_some (0 : Fin 1)
      · simpa [revealFamily] using not_bindingAt_none (0 : Fin 1)
    rw [halfGen, PMF.toOuterMeasure_map_apply, hpre, PMF.toOuterMeasure_apply_singleton]
    exact winProb_fairCoin
  have hneg := h (fun _ => 1) (fun _ => 0) fun _ => Nat.one_le_two_pow
  simp only [hhalf] at hneg
  exact not_negligibleAdv_const (by norm_num) hneg

/-- **Digest binding that fails with probability `1 / 2`**: under `halfGen`, the digests of
`revealHash` do not bind statistically (`SomewhereStatisticallyBindingDigest`); at input length `1`
the key `none`, output with probability `1 / 2`, has a constant digest. -/
theorem not_somewhereStatisticallyBindingDigest_halfGen :
    ¬ SomewhereStatisticallyBindingDigest halfGen fun n N k => (revealFamily n N k).commit := by
  intro h
  have hhalf : ∀ n, ((halfGen n 1 0).toOuterMeasure
      {k | ∃ x x' : Fin 1 → Bool, (revealFamily n 1 k).commit x = (revealFamily n 1 k).commit x' ∧
        x 0 ≠ x' 0}).toReal = 1 / 2 := by
    intro n
    have hpre : (fun b : Bool => if b then (none : Option (Fin 1)) else some 0) ⁻¹'
        {k | ∃ x x' : Fin 1 → Bool, (revealFamily n 1 k).commit x =
          (revealFamily n 1 k).commit x' ∧ x 0 ≠ x' 0} = {true} := by
      ext b
      cases b
      · refine ⟨?_, fun hb => by simp at hb⟩
        rintro ⟨x, x', hc, hne⟩
        exact absurd (eq_of_commit_eq_some (0 : Fin 1) hc) hne
      · exact ⟨fun _ => Set.mem_singleton _,
          fun _ => ⟨fun _ => false, fun _ => true, rfl, by decide⟩⟩
    rw [halfGen, PMF.toOuterMeasure_map_apply, hpre, PMF.toOuterMeasure_apply_singleton]
    exact winProb_fairCoin
  have hneg := h (fun _ => 1) (fun _ => 0) fun _ => Nat.one_le_two_pow
  simp only [hhalf] at hneg
  exact not_negligibleAdv_const (by norm_num) hneg

/-- Key generation that outputs `some i` at the input lengths `N ≤ 2 ^ n` and `none`, which binds
no position, at the input lengths `N > 2 ^ n`. -/
noncomputable def boundedGen (n N : ℕ) (i : Fin N) : PMF (Option (Fin N)) :=
  PMF.pure (if N ≤ 2 ^ n then some i else none)

/-- **Input lengths beyond `2 ^ n` are unconstrained**: `boundedGen` is somewhere statistically
binding with `revealHash`, although its key at the input length `2 ^ n + 1` binds no
position. -/
theorem somewhereStatisticallyBinding_boundedGen :
    SomewhereStatisticallyBinding boundedGen revealFamily ∧
      ∀ n (i : Fin (2 ^ n + 1)), ∀ k ∈ (boundedGen n (2 ^ n + 1) i).support,
        ¬ BindingAt (revealFamily n (2 ^ n + 1) k) i := by
  refine ⟨.of_forall_mem_support fun n N hN i k hk => ?_, fun n i k hk => ?_⟩
  · rw [boundedGen, PMF.mem_support_pure_iff] at hk
    simp only [hN, ↓reduceIte] at hk
    subst hk
    exact bindingAt_some i
  · rw [boundedGen, PMF.mem_support_pure_iff] at hk
    simp only [show ¬ 2 ^ n + 1 ≤ 2 ^ n by omega, ↓reduceIte] at hk
    subst hk
    exact not_bindingAt_none i

end Cslib.Crypto.Protocols.Commitment.SomewhereStatisticallyBindingHash.Tests

end
