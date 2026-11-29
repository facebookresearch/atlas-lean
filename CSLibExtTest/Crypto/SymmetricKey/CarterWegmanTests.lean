/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Hash.PolynomialHashing
public import CSLibExt.Crypto.SymmetricKey.CarterWegman

/-!
# Tests for Carter–Wegman one-time MACs

* **The bound is attained at `ε = 1`.** A constant hash is a `1`-DUF and no better; with a pad,
  the forger that submits the tag of one message as the tag of another wins with probability `1`.
* **Universality is not enough.** The polynomial hash is `ℓ / |F|`-bounded universal but is not a
  DUF; with a pad, the forger that queries `(0)` and adds `1` to the tag forges on `(1)` with
  probability `1`.
* **The bound is attained at `ε = 1 / |F|`.** Multiplication `k * m` over a finite field is a
  `1 / |F|`-DUF, so the affine one-time MAC `k₁ * m + k₂` is forged with probability at most
  `1 / |F|`, and the forger that queries `0` and reuses its tag on `1` reaches it.
* **The pad is needed.** Without it, `k * m` is forged on the message `0` without any query.
* **One query is the limit.** Over `ZMod 3`, two queries reveal both key halves of the affine MAC,
  and a forger that makes them always wins.
* **Two messages are needed.** A forger without queries wins with probability exactly `1 / |T|`
  against the padded MAC, for every hash; on a single message every hash is a `0`-DUF, so the
  one-time bound fails there.
* **A PUF is a DUF**, so the two notions are consistent.
-/

@[expose] public section

namespace Cslib.Crypto.CarterWegman.Tests

open Cslib.Crypto.Framework Cslib.Crypto.CarterWegman Cslib.Crypto.PolynomialHashing
open Cslib.Crypto.Framework.Migration (prfMac)

/-- **Difference probability of an always-equal difference.** If two messages differ by `δ`
under every key and the key type is nonempty, their difference probability at `δ` is `1`. -/
private theorem differenceProbability_eq_one_of_forall_eq {Key Msg Digest : Type*} [Fintype Key]
    [AddCommGroup Digest] (hash : Key → Msg → Digest) (m₀ m₁ : Msg) (δ : Digest)
    (hK : Nonempty Key) (h : ∀ k : Key, hash k m₁ - hash k m₀ = δ) :
    differenceProbability hash m₀ m₁ δ = 1 := by
  unfold differenceProbability
  let p := fun k : Key => hash k m₁ - hash k m₀ = δ
  change ((@Finset.filter Key p (fun k => Classical.propDecidable (p k)) Finset.univ).card :
    ℝ) / Fintype.card Key = 1
  have hfil : @Finset.filter Key p (fun k => Classical.propDecidable (p k)) Finset.univ =
      Finset.univ :=
    @Finset.filter_true_of_mem Key p (fun k => Classical.propDecidable (p k)) Finset.univ
      (fun k _ => h k)
  rw [hfil, Finset.card_univ]
  have hpos : 0 < Fintype.card Key := Fintype.card_pos_iff.mpr hK
  exact div_self (by exact_mod_cast ne_of_gt hpos)

/-- Win probability of a uniform key followed by a pure outcome: the fraction of keys
passing the test. -/
private theorem winProb_bind_pure_uniform {Ω : Type*} [Fintype Ω] [Nonempty Ω] (g : Ω → Bool) :
    winProb ((Cslib.Probability.PMF.uniformOfFintype Ω).bind fun ω => PMF.pure (g ω)) =
      ((Finset.univ.filter fun ω => g ω = true).card : ℝ) / Fintype.card Ω := by
  have h : ((Cslib.Probability.PMF.uniformOfFintype Ω).bind fun ω => PMF.pure (g ω)) =
      (Cslib.Probability.PMF.uniformOfFintype Ω).map g :=
    PMF.bind_pure_comp g _
  rw [h, winProb_map_uniform]

/-- A uniform game that always outputs `true` wins with probability `1`. -/
private theorem winProb_bind_pure_uniform_eq_one {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (g : Ω → Bool) (h : ∀ ω, g ω = true) :
    winProb ((Cslib.Probability.PMF.uniformOfFintype Ω).bind fun ω => PMF.pure (g ω)) = 1 := by
  rw [winProb_bind_pure_uniform]
  rw [Finset.filter_true_of_mem (fun ω _ => h ω), Finset.card_univ]
  have hpos : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr inferInstance
  exact div_self (by exact_mod_cast ne_of_gt hpos)

/-- Freshness for a single-query transcript: the forged message differs from the queried one. -/
private theorem mem_map_fst_singleton {Msg Digest : Type*} (m₀ m₁ : Msg) (t : Digest)
    (h : m₁ ≠ m₀) : m₁ ∉ List.map Prod.fst [(m₀, t)] := by
  have hmap : List.map Prod.fst [(m₀, t)] = [m₀] := rfl
  rw [hmap, List.mem_singleton]
  exact h

/-- Win probability of a mixture with a constant branch probability: if every branch of a bind
wins with probability `c`, so does the mixture. -/
private theorem winProb_bind_eq_of_forall_eq {α : Type*} (μ : PMF α) (H : α → PMF Bool)
    {c : ℝ} (hα : Nonempty α) (h : ∀ x, winProb (H x) = c) :
    winProb (μ.bind H) = c := by
  obtain ⟨x₀⟩ := hα
  have hc : 0 ≤ c := by
    rw [← h x₀]
    exact winProb_nonneg _
  have hH : ∀ x, H x true = ENNReal.ofReal c := fun x => by
    rw [← h x]
    show H x true = ENNReal.ofReal (H x true).toReal
    exact (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm
  show ((μ.bind H) true).toReal = c
  rw [PMF.bind_apply]
  simp only [hH, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
    ENNReal.toReal_ofReal hc]

/-- Ask for the tag `t₀` of `m₀`, then submit `f t₀` as the tag of `m₁`. -/
noncomputable def queryForger {Msg Digest : Type*} (m₀ m₁ : Msg) (f : Digest → Digest) :
    MACForger Msg Digest Unit where
  coins := PMF.pure ()
  forge _ := .liftBind m₀ fun t => .pure (m₁, f t)

/-- Submit `t` as the tag of `m` without any query. -/
noncomputable def guessForger {Msg Digest : Type*} (m : Msg) (t : Digest) :
    MACForger Msg Digest Unit where
  coins := PMF.pure ()
  forge _ := .pure (m, t)

/-- `queryForger` makes one tagging query. -/
theorem queryForger_queryBounded {Msg Digest : Type*} (m₀ m₁ : Msg) (f : Digest → Digest) :
    (queryForger m₀ m₁ f).QueryBounded 1 := by
  intro r
  exact FreeM.isQueryBounded_liftBind fun _ => FreeM.isQueryBounded_pure 0 _

/-- `guessForger` makes no tagging query. -/
theorem guessForger_queryBounded {Msg Digest : Type*} (m : Msg) (t : Digest) :
    (guessForger m t).QueryBounded 0 := by
  intro r
  exact FreeM.isQueryBounded_pure 0 _

/-- A constant hash is a `1`-DUF. -/
theorem const_isDifferenceUnpredictable_one {Key Msg Digest : Type*} [Fintype Key]
    [Nonempty Key] [AddCommGroup Digest] (c : Digest) :
    IsDifferenceUnpredictable (fun (_ : Key) (_ : Msg) => c) 1 := by
  refine ⟨inferInstance, zero_le_one, fun m₀ m₁ _ δ => ?_⟩
  have hpos : (0 : ℝ) < Fintype.card Key :=
    by exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty Key)
  unfold differenceProbability
  rw [div_le_one hpos]
  exact_mod_cast Finset.card_le_univ _

/-- A constant hash is not an `ε`-DUF for any `ε < 1` once there are two messages: the
difference `0` occurs under every key. -/
theorem const_not_isDifferenceUnpredictable {Key Msg Digest : Type*} [Fintype Key]
    [AddCommGroup Digest] (c : Digest) {m₀ m₁ : Msg} (hm : m₀ ≠ m₁) {ε : ℝ} (hε : ε < 1) :
    ¬ IsDifferenceUnpredictable (fun (_ : Key) (_ : Msg) => c) ε := by
  intro h
  obtain ⟨hne, -, hbound⟩ := h
  have hle := hbound m₀ m₁ hm 0
  have heq := differenceProbability_eq_one_of_forall_eq (fun (_ : Key) (_ : Msg) => c) m₀ m₁ 0
    hne (fun _ => sub_self c)
  rw [heq] at hle
  linarith

/-- **Boundary `ε = 1`.** With a constant hash and a pad, the forger that submits the tag of `m₀`
as the tag of `m₁ ≠ m₀` always wins. -/
theorem macAdvantage_const_queryForger {Key Msg Digest : Type*} [Fintype Key] [Nonempty Key]
    [Fintype Digest] [AddCommGroup Digest] [DecidableEq Digest] [DecidableEq Msg] (c : Digest)
    {m₀ m₁ : Msg} (hm : m₀ ≠ m₁) :
    macAdvantage (prfMac (padHash fun (_ : Key) (_ : Msg) => c)) (queryForger m₀ m₁ id) = 1 := by
  simp only [macAdvantage, macGame, prfMac, EncryptThenMac.detMac_gen,
    EncryptThenMac.detMac_tag, EncryptThenMac.detMac_verify, queryForger,
    OracleComp.evalLog, PMF.pure_bind, PMF.pure_map]
  apply winProb_bind_pure_uniform_eq_one
  intro k
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rfl
  · rw [show List.map Prod.fst [(m₀, padHash (fun (_ : Key) (_ : Msg) => c) k m₀)] = [m₀]
      from rfl, List.mem_singleton]
    exact Ne.symm hm

/-- The polynomial hash is not an `ε`-DUF for any `ε < 1` on messages of length at most `ℓ ≥ 1`:
the messages `(1)` and `(0)` hash to `k + 1` and `k` (Boneh and Shoup, Section 7.4). -/
theorem polyHash_not_isDifferenceUnpredictable {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {ε : ℝ} (hε : ε < 1) :
    ¬ IsDifferenceUnpredictable
      (fun (k : F) (m : {m : List F // m.length ≤ ℓ}) => polyHash k m.1) ε := by
  intro h
  obtain ⟨hne, -, hbound⟩ := h
  have h0 : ([0] : List F).length ≤ ℓ := by simpa using hℓ
  have h1 : ([1] : List F).length ≤ ℓ := by simpa using hℓ
  have hne' : (⟨[0], h0⟩ : {m : List F // m.length ≤ ℓ}) ≠ ⟨[1], h1⟩ := by simp
  have hle := hbound _ _ hne' 1
  have heq := differenceProbability_eq_one_of_forall_eq
    (fun (k : F) (m : {m : List F // m.length ≤ ℓ}) => polyHash k m.1)
    ⟨[0], h0⟩ ⟨[1], h1⟩ 1 hne fun k => by
      have e1 : polyHash k [(1 : F)] = k + 1 := by simp [polyHash]
      have e0 : polyHash k [(0 : F)] = k := by simp [polyHash]
      show polyHash k [1] - polyHash k [0] = 1
      rw [e1, e0]
      ring
  rw [heq] at hle
  linarith

/-- **Universality is not enough** (Boneh and Shoup, Remark 7.5). The polynomial hash is
`ℓ / |F|`-bounded universal (`polyHash_isBoundedUniversal`), but with a pad the forger that
queries `(0)` and submits its tag plus `1` as the tag of `(1)` always wins. -/
theorem macAdvantage_polyHash_queryForger {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    macAdvantage
        (prfMac (padHash fun (k : F) (m : {m : List F // m.length ≤ ℓ}) => polyHash k m.1))
        (queryForger ⟨[0], List.length_singleton.trans_le hℓ⟩
          ⟨[1], List.length_singleton.trans_le hℓ⟩ (· + 1)) = 1 := by
  simp only [macAdvantage, macGame, prfMac, EncryptThenMac.detMac_gen,
    EncryptThenMac.detMac_tag, EncryptThenMac.detMac_verify, queryForger,
    OracleComp.evalLog, PMF.pure_bind, PMF.pure_map]
  apply winProb_bind_pure_uniform_eq_one
  intro k
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · have e1 : polyHash k.1 [(1 : F)] = k.1 + 1 := by simp [polyHash]
    have e0 : polyHash k.1 [(0 : F)] = k.1 := by simp [polyHash]
    show polyHash k.1 [0] + k.2 + 1 = polyHash k.1 [1] + k.2
    rw [e1, e0]
    ring
  · apply mem_map_fst_singleton
    simp

/-- Multiplication `k * m` over a finite field is a `1 / |F|`-DUF: for `m₀ ≠ m₁` the equation
`k * m₁ - k * m₀ = δ` has exactly one solution `k`. -/
theorem mul_isDifferenceUnpredictable {F : Type*} [Field F] [Fintype F] :
    IsDifferenceUnpredictable (fun (k m : F) => k * m) (1 / Fintype.card F) := by
  refine ⟨⟨0⟩, by positivity, fun m₀ m₁ hne δ => ?_⟩
  have hdiff : m₁ - m₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hsol : ∀ k : F, (k * m₁ - k * m₀ = δ) ↔ k = δ / (m₁ - m₀) := fun k => by
    rw [← mul_sub, eq_div_iff hdiff]
  unfold differenceProbability
  let p := fun k : F => k * m₁ - k * m₀ = δ
  change ((@Finset.filter F p (fun k => Classical.propDecidable (p k)) Finset.univ).card :
    ℝ) / Fintype.card F ≤ 1 / Fintype.card F
  have hkeys : @Finset.filter F p (fun k => Classical.propDecidable (p k)) Finset.univ =
      {δ / (m₁ - m₀)} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    show (k * m₁ - k * m₀ = δ) ↔ k = δ / (m₁ - m₀)
    exact hsol k
  rw [hkeys]
  simp

/-- The affine one-time MAC `k₁ * m + k₂` over a finite field: every forger with at most one
tagging query forges with probability at most `1 / |F|`. -/
theorem macAdvantage_affine_le {F R : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A : MACForger F F R) (hA : A.QueryBounded 1) :
    macAdvantage (prfMac (padHash fun (k m : F) => k * m)) A ≤ 1 / Fintype.card F := by
  exact IsDifferenceUnpredictable.macAdvantage_prfMac_padHash_le mul_isDifferenceUnpredictable A
    hA

/-- **Boundary `ε = 1 / |F|`.** Against the affine MAC, the forger that queries `0` and submits the
answer as the tag of `1` wins exactly when `k₁ = 0`. -/
theorem macAdvantage_affine_queryForger {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    macAdvantage (prfMac (padHash fun (k m : F) => k * m)) (queryForger 0 1 id) =
      1 / Fintype.card F := by
  simp only [macAdvantage, macGame, prfMac, EncryptThenMac.detMac_gen,
    EncryptThenMac.detMac_tag, EncryptThenMac.detMac_verify, queryForger,
    OracleComp.evalLog, PMF.pure_bind, PMF.pure_map]
  rw [winProb_bind_pure_uniform]
  show ((Finset.univ.filter (fun k : F × F =>
    (decide (id (padHash (fun (k m : F) => k * m) k 0) =
      padHash (fun (k m : F) => k * m) k 1) &&
      decide ((1 : F) ∉ List.map Prod.fst [((0 : F), padHash (fun (k m : F) => k * m) k 0)])) =
      true)).card : ℝ) / Fintype.card (F × F) = 1 / Fintype.card F
  have hfilter : Finset.univ.filter (fun k : F × F =>
      (decide (id (padHash (fun (k m : F) => k * m) k 0) =
        padHash (fun (k m : F) => k * m) k 1) &&
        decide ((1 : F) ∉ List.map Prod.fst [((0 : F), padHash (fun (k m : F) => k * m) k 0)])) =
        true) =
      Finset.univ.filter (fun k : F × F => k.1 = 0) := by
    apply Finset.filter_congr
    intro k _
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      have h1 : k.1 * 0 + k.2 = k.1 * 1 + k.2 := h.1
      have h2 : (0 : F) + k.2 = k.1 + k.2 := by simpa using h1
      exact (add_right_cancel h2).symm
    · intro hk
      refine ⟨?_, mem_map_fst_singleton (0 : F) (1 : F) _ one_ne_zero⟩
      show k.1 * 0 + k.2 = k.1 * 1 + k.2
      simp [hk]
  have hmap : Finset.univ.filter (fun k : F × F => k.1 = 0) =
      Finset.map ⟨fun k2 : F => (0, k2), fun a b h => congrArg Prod.snd h⟩
        Finset.univ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨-, hk⟩
      exact ⟨k.2, Finset.mem_univ k.2, Prod.ext hk.symm rfl⟩
    · rintro ⟨a, -, rfl⟩
      exact ⟨Finset.mem_univ _, rfl⟩
  rw [hfilter, hmap, Finset.card_map, Finset.card_univ, Fintype.card_prod]
  have hF : (Fintype.card F : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Fintype.card_pos_iff.mpr ⟨0⟩)
  push_cast
  field_simp

/-- **The pad is needed.** Used directly as a MAC, the `1 / |F|`-DUF `k * m` is forged on `0`
with probability `1` without any query: every key tags `0` with `0`. -/
theorem macAdvantage_mul_guessForger {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    macAdvantage (prfMac fun (k m : F) => k * m) (guessForger 0 0) = 1 := by
  simp only [macAdvantage, macGame, prfMac, EncryptThenMac.detMac_gen,
    EncryptThenMac.detMac_tag, EncryptThenMac.detMac_verify, guessForger,
    OracleComp.evalLog, PMF.pure_bind, PMF.pure_map]
  apply winProb_bind_pure_uniform_eq_one
  intro k
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact (mul_zero k).symm
  · simp

/-- Over `ZMod 3`: ask for the tags `t₀` of `0` and `t₁` of `1`, then submit `2 * (t₁ - t₀) + t₀`
as the tag of `2`. -/
noncomputable def affineTwoQueryForger : MACForger (ZMod 3) (ZMod 3) Unit where
  coins := PMF.pure ()
  forge _ := .liftBind 0 fun t₀ => .liftBind 1 fun t₁ => .pure (2, 2 * (t₁ - t₀) + t₀)

/-- `affineTwoQueryForger` makes two tagging queries. -/
theorem affineTwoQueryForger_queryBounded : affineTwoQueryForger.QueryBounded 2 := by
  intro r
  exact FreeM.isQueryBounded_liftBind fun _ =>
    FreeM.isQueryBounded_liftBind fun _ => FreeM.isQueryBounded_pure 0 _

/-- **One query is the limit.** Two answers `k₂` and `k₁ + k₂` reveal the key of the affine MAC
over `ZMod 3`, so `affineTwoQueryForger` always wins, while every forger with at most one query
wins with probability at most `1 / 3` (`macAdvantage_affine_le`). -/
theorem macAdvantage_affine_twoQueryForger :
    macAdvantage (prfMac (padHash fun (k m : ZMod 3) => k * m)) affineTwoQueryForger = 1 := by
  simp only [macAdvantage, macGame, prfMac, EncryptThenMac.detMac_gen,
    EncryptThenMac.detMac_tag, EncryptThenMac.detMac_verify, affineTwoQueryForger,
    OracleComp.evalLog, PMF.pure_bind, PMF.pure_map]
  apply winProb_bind_pure_uniform_eq_one
  intro k
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · simp only [padHash]
    ring
  · show (2 : ZMod 3) ∉ [(0 : ZMod 3), 1]
    decide

/-- **A forger without queries wins with probability `1 / |T|`** against the padded MAC, for every
hash: the pad makes the tag of each message uniform. -/
theorem macAdvantage_padHash_of_queryBounded_zero {Key Msg Digest R : Type*} [Fintype Key]
    [Nonempty Key] [Fintype Digest] [AddCommGroup Digest] [DecidableEq Digest] [DecidableEq Msg]
    (hash : Key → Msg → Digest) (A : MACForger Msg Digest R) (hA : A.QueryBounded 0) :
    macAdvantage (prfMac (padHash hash)) A = 1 / Fintype.card Digest := by
  have hpure : ∀ r, ∃ x : Msg × Digest, A.forge r = .pure x := fun r => by
    have h0 : FreeM.IsQueryBoundedWith (fun _ _ => True) 0 (A.forge r) := hA r
    obtain ⟨x, hx, -⟩ := FreeM.eq_pure_of_isQueryBoundedWith_zero h0
    exact ⟨x, hx⟩
  choose f hf using hpure
  have hgame : ∀ (k : Key × Digest) (r : R),
      ((OracleComp.evalLog (fun m => PMF.pure (padHash hash k m)) (A.forge r)).map fun p =>
        decide (p.1.2 = padHash hash k p.1.1) && decide (p.1.1 ∉ p.2.map Prod.fst)) =
      PMF.pure (decide ((f r).2 = padHash hash k (f r).1)) := fun k r => by
    rw [hf r, OracleComp.evalLog_pure, PMF.pure_map]
    congr 1
    simp
  simp only [macAdvantage, macGame, prfMac, EncryptThenMac.detMac_gen,
    EncryptThenMac.detMac_tag, EncryptThenMac.detMac_verify, hgame]
  rw [PMF.bind_comm]
  obtain ⟨r₀, -⟩ := A.coins.support_nonempty
  refine winProb_bind_eq_of_forall_eq _ _ ⟨r₀⟩ ?_
  intro r
  rw [winProb_bind_pure_uniform]
  show ((Finset.univ.filter (fun k : Key × Digest =>
    decide ((f r).2 = padHash hash k (f r).1) = true)).card : ℝ) /
      Fintype.card (Key × Digest) = 1 / Fintype.card Digest
  have hfilter : Finset.univ.filter (fun k : Key × Digest =>
      decide ((f r).2 = padHash hash k (f r).1) = true) =
      Finset.univ.filter (fun k : Key × Digest => k.2 = (f r).2 - hash k.1 (f r).1) := by
    apply Finset.filter_congr
    intro k _
    simp only [decide_eq_true_eq]
    simp only [padHash]
    constructor
    · intro h
      rw [h, add_sub_cancel_left]
    · intro h
      rw [h, add_comm (hash k.1 (f r).1), sub_add_cancel]
  have hmap : Finset.univ.filter (fun k : Key × Digest => k.2 = (f r).2 - hash k.1 (f r).1) =
      Finset.map ⟨fun k1 : Key => (k1, (f r).2 - hash k1 (f r).1),
        fun a b h => congrArg Prod.fst h⟩ Finset.univ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨-, hk⟩
      exact ⟨k.1, Finset.mem_univ k.1, Prod.ext rfl hk.symm⟩
    · rintro ⟨a, -, rfl⟩
      exact ⟨Finset.mem_univ _, rfl⟩
  rw [hfilter, hmap, Finset.card_map, Finset.card_univ, Fintype.card_prod]
  have hK : (Fintype.card Key : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Fintype.card_pos_iff.mpr inferInstance)
  have hD : (Fintype.card Digest : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Fintype.card_pos_iff.mpr inferInstance)
  push_cast
  field_simp

/-- On a single message every hash is a `0`-DUF: there are no two distinct messages. -/
theorem unit_isDifferenceUnpredictable_zero :
    IsDifferenceUnpredictable (fun (_ : Unit) (_ : Unit) => (0 : ZMod 2)) 0 := by
  refine ⟨inferInstance, le_refl 0, fun m₀ m₁ hne δ => ?_⟩
  exact absurd (Subsingleton.elim m₀ m₁) hne

/-- **Two messages are needed.** For the single message `()`, the one-time bound with
`ε = 0` fails for the padded MAC, although its hash is a `0`-DUF
(`unit_isDifferenceUnpredictable_zero`): a forger without queries wins with probability `1 / 2`. -/
theorem not_forall_macAdvantage_padHash_unit_le_zero :
    ¬ ∀ A : MACForger Unit (ZMod 2) Unit, A.QueryBounded 1 →
      macAdvantage (prfMac (padHash fun (_ : Unit) (_ : Unit) => (0 : ZMod 2))) A ≤ 0 := by
  intro h
  have h0 : (guessForger (() : Unit) (0 : ZMod 2)).QueryBounded 0 :=
    guessForger_queryBounded (() : Unit) (0 : ZMod 2)
  have h1 : (guessForger (() : Unit) (0 : ZMod 2)).QueryBounded 1 :=
    fun r => FreeM.IsQueryBounded.mono (Nat.zero_le 1) (h0 r)
  have hle := h _ h1
  have heq : macAdvantage (prfMac (padHash fun (_ : Unit) (_ : Unit) => (0 : ZMod 2)))
      (guessForger (() : Unit) (0 : ZMod 2)) = 1 / Fintype.card (ZMod 2) :=
    macAdvantage_padHash_of_queryBounded_zero _ _ h0
  rw [heq] at hle
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  rw [hcard] at hle
  norm_num at hle

/-- **A PUF is a DUF** (Boneh and Shoup, Section 7.6.1): the adversary that asks for the hash of
`m₀` and guesses its answer plus `δ` for `m₁` wins exactly when the difference is `δ`. -/
theorem isDifferenceUnpredictable_of_isPairwiseUnpredictable {Key Msg Digest : Type*}
    [Fintype Key] [AddCommGroup Digest] {hash : Key → Msg → Digest} {ε : ℝ}
    (h : IsPairwiseUnpredictable hash ε) : IsDifferenceUnpredictable hash ε := by
  obtain ⟨hne, hε, hbound⟩ := h
  refine ⟨hne, hε, fun m₀ m₁ hne' δ => ?_⟩
  have hle := hbound m₀ (fun t₀ => (m₁, t₀ + δ))
  have heq : pairwisePredictionProbability hash m₀ (fun t₀ => (m₁, t₀ + δ)) =
      differenceProbability hash m₀ m₁ δ := by
    unfold pairwisePredictionProbability differenceProbability
    congr 1
    congr 1
    congr 1
    classical
    apply Finset.filter_congr
    intro k _
    constructor
    · intro hcon
      have h2 : hash k m₁ = hash k m₀ + δ := hcon.2
      rw [h2, add_sub_cancel_left]
    · intro hdiff
      refine ⟨?_, ?_⟩
      · exact Ne.symm hne'
      · have hgoal : hash k m₁ = hash k m₀ + δ := by
          rw [← hdiff, add_comm (hash k m₀) (hash k m₁ - hash k m₀), sub_add_cancel]
        exact hgoal
  rw [heq] at hle
  exact hle

end Cslib.Crypto.CarterWegman.Tests
