/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Protocols.PrivateInformationRetrievalSchemes
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Sharp query-mask support in two-server parity PIR

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.6, pp. 272–273. Vadhan defines individual-server privacy and asks for protocols
from smooth codes. The restricted two-server mask characterization and extremal bounds are proved
here for linear answers combined by XOR.
-/

@[expose] public section
open Finset Cslib.Crypto.PrivateInformationRetrieval
open scoped ENNReal

namespace PrivateParityQueryMasks

variable {n k : ℕ} {R : Type*}
local notation "F" => ZMod 2
local notation "Mask" n => Fin n → F

/-- **One parity answer.** A server with query mask `a` returns the binary inner product with
its copy `x` of the database. Addition in `ZMod 2` is XOR.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.6, p. 272, allows general server computations. The one-parity-answer restriction
is imposed here. -/
def dot (x a : Mask n) : F := ∑ j, x j * a j

/-- **Single-coordinate toggle vector.** The mask `unit i` has a one precisely at the requested
coordinate. Adding it changes parity and leaves all other coordinates unchanged.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.6, pp. 272–273. These are the query differences forced by the parity-answer model
studied here. -/
def unit (i : Fin n) : Mask n := fun j => if i = j then 1 else 0

/-- **Restricted scheme in the ordinary PIR model.** On arbitrary coins `r` with law `μ`,
send `A i r` to server false and `B i r` to server true. The client adds the two parity answers
and uses no retained state. Correctness in this model includes every coin value, even null ones.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.6, pp. 272–273, defines the noncommunicating-server setting. The two-server
parity specialization and lower bound are local. -/
def scheme (μ : PMF R) (A B : Fin n → R → (Mask n)) :
    UniformScheme n F Bool (Mask n) F R Unit where
  coins := μ
  query i r := (fun s => if s then B i r else A i r, ())
  answer _ := dot
  reconstruct _ y := y false + y true

private theorem twice (a : Mask n) : a + a = 0 := by
  funext j; exact (by decide : ∀ x : F, x + x = 0) (a j)

private theorem undo (a v : Mask n) : a + v + v = a := by rw [add_assoc, twice, add_zero]

/-- **Correctness forces the mask difference, outcome by outcome.** For every database,
index and coin value, adding the two returned parities gives the requested bit if and only if
the second mask is the first mask toggled at that index. Single-coordinate databases suffice
for necessity; no privacy or assumptions on the coin probabilities are needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.6, p. 272, specifies correct recovery. This iff for restricted answer functions
is proved here. -/
theorem correct_iff (μ : PMF R) (A B : Fin n → R → (Mask n)) :
    (scheme μ A B).PerfectlyCorrect ↔ ∀ i r, B i r = A i r + unit i := by
  change (∀ x i r, dot x (A i r) + dot x (B i r) = x i) ↔ _
  have probe (i : Fin n) (a : Mask n) : dot (unit i) a = a i := by simp [dot, unit, ite_mul]
  constructor
  · intro h i r; funext j; have e := h (unit j) i r; rw [probe, probe] at e
    change B i r j = A i r j + unit i j
    rw [show unit i j = unit j i by simp [unit, eq_comm], ← e, ← add_assoc]
    simp [(by decide : ∀ b : F, b + b = 0)]
  · intro h x i r; rw [h]; simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]
    rw [← add_assoc, (by decide : ∀ b : F, b + b = 0), zero_add]; simp [unit, mul_ite]

private theorem law_shift (μ : PMF R) (A B : Fin n → R → (Mask n))
    (hc : (scheme μ A B).PerfectlyCorrect) (i : Fin n) (m : Mask n) :
    (μ.map (B i)) m = (μ.map (A i)) (m + unit i) := by
  classical
  simp only [PMF.map_apply]; apply tsum_congr; intro r
  rw [(correct_iff _ _ _).1 hc i r]
  have eq : m = A i r + unit i ↔ m + unit i = A i r :=
    ⟨fun e => by rw [e, undo], fun e => by rw [← e, undo]⟩
  by_cases h : m = A i r + unit i
  · simp [h, undo]
  · simp [h, mt eq.mpr h]

private theorem private_iff (μ : PMF R) (A B : Fin n → R → (Mask n)) :
    (scheme μ A B).PerfectlyPrivate ↔
      (∀ i j, μ.map (A i) = μ.map (A j)) ∧ (∀ i j, μ.map (B i) = μ.map (B j)) := by
  constructor
  · exact fun h => ⟨h false, h true⟩
  · rintro ⟨a, b⟩ s; cases s <;> assumption

/-- **Double-toggle invariance.** Fix the first server's marginal at request `o`. With perfect
correctness and privacy separately for each of the two servers, its mass at `m` is invariant
under addition of any `e_i+e_j` (also when `i=j`). The second marginal at any request is the
first shifted by that request's one-coordinate toggle, not an independent sample.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.6, p. 272, requires each query law to be independent of the request. This
translation invariance uses that requirement for both servers. -/
theorem double_toggle (μ : PMF R) (A B : Fin n → R → (Mask n))
    (hc : (scheme μ A B).PerfectlyCorrect) (hp : (scheme μ A B).PerfectlyPrivate) (o i j : Fin n)
    (m : Mask n) : (μ.map (A o)) (m + unit i + unit j) = (μ.map (A o)) m := by
  obtain ⟨ha, hb⟩ := (private_iff _ _ _).1 hp
  rw [ha o j, ← law_shift _ _ _ hc, hb j i, law_shift _ _ _ hc, undo, ha i j]

private theorem generate {L : (Mask n) → ℝ≥0∞} (o : Fin n)
    (hi : ∀ m i j, L (m + unit i + unit j) = L m) (v : Mask n) (hv : ∑ j, v j = 0) :
    ∀ m, L (m + v) = L m := by
  let a (j : Fin n) : Mask n := fun k => v j * (unit j k + unit o k)
  have eq : ∑ j, a j = v := by
    funext k; by_cases h : o = k <;> simp [a, unit, h, mul_add, mul_ite, sum_add_distrib, hv]
  have h (s : Finset (Fin n)) : ∀ m, L (m + ∑ j ∈ s, a j) = L m := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      intro m; rw [sum_insert hj, ← add_assoc, ih]
      have c := (by decide : ∀ b : F, b = 0 ∨ b = 1) (v j)
      rcases c with h₀ | h₁
      · have he : a j = 0 := by funext k; simp [a, h₀]
        simp [he]
      · have he : a j = unit j + unit o := by funext k; simp [a, h₁]
        rw [he, ← add_assoc, hi]
  simpa only [eq] using h univ

/-- **Classification by parity.** Under correctness and individual privacy, two masks with
the same coordinate sum in `ZMod 2` have exactly equal point masses at the first server.
This is invariance under every even-weight translation, not merely under permutations of
coordinates. The two class masses per mask need not equal one another.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.6, pp. 272–273. The parity-class description of the restricted scheme's common
law is derived here, not an assertion of the exercise. -/
theorem classes (μ : PMF R) (A B : Fin n → R → (Mask n)) (hc : (scheme μ A B).PerfectlyCorrect)
    (hp : (scheme μ A B).PerfectlyPrivate) (o : Fin n) (a b : Mask n) (he : ∑ j, a j = ∑ j, b j) :
    (μ.map (A o)) a = (μ.map (A o)) b := by
  have h := generate o (fun m i j => double_toggle μ A B hc hp o i j m) (a - b)
    (by simp [sum_sub_distrib, he]) b
  simpa using h

private def fiber (k : ℕ) (b : F) := univ.filter fun a : Fin (k + 1) → F => ∑ j, a j = b

private theorem card_fiber (b : F) : (fiber k b).card = 2 ^ k := by
  let E : (Mask k) ≃ ↥(fiber k b) :=
    { toFun := fun a => ⟨Fin.cons (b - ∑ j, a j) a, by simp [fiber, Fin.sum_univ_succ]⟩
      invFun := fun a => Fin.tail a.val
      left_inv := fun a => Fin.tail_cons ..
      right_inv := fun a => by
        obtain ⟨a, ha⟩ := a; apply Subtype.ext; funext j; induction j using Fin.cases with
        | zero =>
          have h : a 0 + (∑ j : Fin k, a j.succ) = b := by
            simpa only [fiber, mem_filter, mem_univ, true_and, Fin.sum_univ_succ] using ha
          exact sub_eq_iff_eq_add.mpr h.symm
        | succ j => simp [Fin.tail] }
  simpa [ZMod.card] using (Fintype.card_congr E).symm

/-- **Positive query masks.** Enumerate exactly those masks with nonzero point mass under the
specified one-server marginal `L`. In particular this does not count unused alphabet symbols
or values generated only by probability-zero coins.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.6, p. 272. This support count is the local cost metric. -/
noncomputable def masks (L : PMF (Mask n)) : Finset (Mask n) := by
  classical exact univ.filter fun a => L a ≠ 0

private theorem same_class (μ : PMF R) (A B : Fin n → R → (Mask n))
    (hc : (scheme μ A B).PerfectlyCorrect) (hp : (scheme μ A B).PerfectlyPrivate) (s : Bool)
    (i : Fin n) (a b : Mask n) (he : ∑ j, a j = ∑ j, b j) :
    (scheme μ A B).queryLaw s i a = (scheme μ A B).queryLaw s i b := by
  cases s
  · exact classes μ A B hc hp i a b he
  · change μ.map (B i) a = μ.map (B i) b
    rw [law_shift _ _ _ hc, law_shift _ _ _ hc]; apply classes μ A B hc hp i
    simp [sum_add_distrib, he]

/-- **Query support lower bound for each server.** For `k+1` binary entries, arbitrary coin
law, all-database correctness and one-server privacy, the query law at each server and each
index has at least `2^k` positive masks. This includes a one-entry database (`k=0`). The proof
fills the entire parity class of any one support point, not just a subset of queried indices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.6, pp. 272–273, asks for PIR constructions. This support lower bound for
dot-product responders and XOR decoding is proved here. -/
theorem support_lower (μ : PMF R) (A B : Fin (k + 1) → R → (Mask(k + 1)))
    (hc : (scheme μ A B).PerfectlyCorrect) (hp : (scheme μ A B).PerfectlyPrivate)
    (s : Bool) (i : Fin (k + 1)) : 2 ^ k ≤ (masks ((scheme μ A B).queryLaw s i)).card := by
  classical
  obtain ⟨a, ha⟩ := ((scheme μ A B).queryLaw s i).support_nonempty
  rw [← card_fiber (∑ j, a j)]
  apply card_le_card; intro b hb
  simp only [masks, mem_filter, mem_univ, true_and]
  rw [same_class μ A B hc hp s i b a ((mem_filter.mp hb).2)]
  exact (PMF.mem_support_iff _ _).mp ha

/-- **Even-mask coin law.** Choose uniformly from all masks on `k+1` coordinates whose sum is
zero in the binary field. Odd masks have probability zero; the all-zero mask always exists.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.6, pp. 272–273. This parity-class law is the witness for sharpness of the
restricted support bound, not the exercise's smooth-code construction. -/
noncomputable def coins (k : ℕ) : PMF (Mask(k + 1)) :=
  PMF.ofFintype (fun a => if (∑ j, a j) = 0 then ((2 : ℝ≥0∞) ^ k)⁻¹ else 0) (by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    change ((fiber k 0).card : ℝ≥0∞) * _ = 1
    rw [card_fiber, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by positivity) (by finiteness))

/-- **Protocol attaining the lower bound.** Send the uniformly sampled even mask to the first
server and its translate by `unit i` to the second. Both servers return a single parity.
The pair is correlated: the two masks together determine the requested entry.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.6, pp. 272–273. This support-optimal special-case protocol and its analysis are
local. -/
noncomputable def optimal (k : ℕ) :=
  scheme (coins k) (fun _ r => r) (fun i r => r + unit i)

private theorem coin_mass (a : Mask(k + 1)) :
    coins k a = if ∑ j, a j = 0 then ((2 : ℝ≥0∞) ^ k)⁻¹ else 0 := rfl

/-- **Sharpness and exact marginals.** In the even-mask protocol for `k+1` database bits,
both one-server laws are index-independent. The first is uniform on the even masks, the second
uniform on the odd masks; each support has exactly `2^k` members. Recovery is exact for all
coin values and all databases, not only on average over the supported coins.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.6, pp. 272–273, requires individual marginal privacy. The two explicit uniform
laws and sharpness for parity masks are established here. -/
theorem attainment (k : ℕ) : (optimal k).PerfectlyCorrect ∧ (optimal k).PerfectlyPrivate ∧
    ∀ (s : Bool) (i : Fin (k + 1)), (masks ((optimal k).queryLaw s i)).card = 2 ^ k ∧
      ∀ a, (optimal k).queryLaw s i a =
        if (∑ j, a j) = (if s then 1 else 0) then ((2 : ℝ≥0∞) ^ k)⁻¹ else 0 := by
  classical
  have hc : (optimal k).PerfectlyCorrect := (correct_iff ..).2 fun _ _ => rfl
  have eq (s : Bool) (i : Fin (k + 1)) (a : Mask(k + 1)) : (optimal k).queryLaw s i a =
      if (∑ j, a j) = (if s then 1 else 0) then ((2 : ℝ≥0∞) ^ k)⁻¹ else 0 := by
    cases s
    · change (coins k).map id a = _; rw [PMF.map_id]; exact coin_mass a
    · change (coins k).map (fun r => r + unit i) a = _
      rw [law_shift (coins k) (fun _ r => r) (fun i r => r + unit i) hc i a]
      change (coins k).map id (a + unit i) = _
      rw [PMF.map_id, coin_mass]; simp [sum_add_distrib, unit,
        (by decide : ∀ b : F, b + 1 = 0 ↔ b = 1)]
  refine ⟨hc, fun s i j => PMF.ext fun a => (eq s i a).trans (eq s j a).symm,
    fun s i => ⟨?_, eq s i⟩⟩
  rw [← card_fiber (if s then 1 else 0)]
  congr 1; ext a; simp [masks, eq, fiber]

/-- **Joint privacy fails.** For distinct requested indices, the joint masks of a correct
parity-answer scheme can never be the same ordered pair, even under different coins. Adding
the two visible queries reveals the one-hot request. This is consistent with individual privacy.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.6, p. 272, assumes noncommunicating servers. The joint-transcript obstruction
concerns only the parity-mask model proved here. -/
theorem joint (μ : PMF R) (A B : Fin n → R → (Mask n)) (hc : (scheme μ A B).PerfectlyCorrect)
    {i j : Fin n} (h : i ≠ j) (r t : R) : (A i r, B i r) ≠ (A j t, B j t) := by
  intro eq; obtain ⟨ha, hb⟩ := Prod.mk.inj eq
  rw [(correct_iff _ _ _).1 hc i r, (correct_iff _ _ _).1 hc j t, ha] at hb
  have hh := congrFun (add_left_cancel hb) i
  simp [unit, Ne.symm h] at hh

/-- **Converse for a fixed first-mask law.** Draw the first mask directly from any law `P`,
independently of the requested index, and toggle its requested coordinate to form the second
mask. On a nonempty database, this always-correct scheme is individually private *iff* `P`
is constant within each parity class. No uniformity between even and odd masks is necessary.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.6, p. 272, requires index-independent marginals. The characterization of all
admissible first-mask laws in this restricted model is local. -/
theorem fixed_law_iff (o : Fin n) (P : PMF (Mask n)) :
    let S := scheme P (fun _ a => a) (fun i a => a + unit i)
    S.PerfectlyCorrect ∧ (S.PerfectlyPrivate ↔
      ∀ a b, (∑ j, a j) = (∑ j, b j) → P a = P b) := by
  intro S
  have hc : S.PerfectlyCorrect := (correct_iff ..).2 fun _ _ => rfl
  refine ⟨hc, ?_, ?_⟩
  · intro hp a b he
    have h := classes P (fun _ a => a) (fun i a => a + unit i) hc hp o a b he
    change P.map id a = P.map id b at h; simpa only [PMF.map_id] using h
  · intro h; apply (private_iff ..).2; refine ⟨fun _ _ => rfl, ?_⟩
    intro i j; ext a
    have eq (l : Fin n) := law_shift P (fun _ a => a) (fun i a => a + unit i) hc l a
    rw [eq, eq]; change P.map id (a + unit i) = P.map id (a + unit j)
    rw [PMF.map_id]; apply h; simp [sum_add_distrib, unit]

end PrivateParityQueryMasks
