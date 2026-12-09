/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Trading networks with imperfectly transferable utility

In a trading network with imperfectly transferable utility, each firm's utility is a function of its
trades and of the transfers it receives on them, continuous and increasing in the transfers
(`ITUTradingNetwork`); with utilities quasilinear in the transfers it is the model with transferable
utility (`ofValuation`). Every competitive equilibrium outcome is trail-stable: it is individually
rational, and no trail of contracts, each sold by the buyer of the one before, locally blocks it
(`IsCompetitiveEquilibriumOutcome.isTrailStable`). Only the monotonicity of utility in transfers is
used.

## Main definitions

* `ITUTradingNetwork`: a trading network with imperfectly transferable utility.

## Main results

* `IsCompetitiveEquilibriumOutcome.isTrailStable`: competitive equilibrium outcomes are
  trail-stable.

## Implementation notes

* The structure takes any types `F` and `Ω`; the demand, competitive equilibria and their outcomes
  assume `Fintype Ω`.
* Utilities take values in `EReal`, never `⊤`, with `⊥` for `-∞`. They are defined for all sets of
  trades and all transfer vectors `Ω → ℝ`, and depend only on the firm's own trades and on the
  transfers on them (`util_filter`, `util_congr`): they are the source's utilities on the subsets of
  `Ω_f` and on `ℝ^{Ω_f}`.
* A firm chooses from any set of contracts, among its finite outcomes of contracts involving the
  firm (`choice`). Trails are nonempty lists, which may pass a firm more than once.
* The theorem is proved for `LocallyImproves`: a trail along which no firm keeps just its contracts
  of the outcome among its choices, which every locally blocking trail is
  (`LocallyBlocks.locallyImproves`). At a competitive equilibrium `[Ξ; p]`, a firm offered contracts
  no better for it than `p` keeps its contracts of `κ([Ξ; p])` among its choices
  (`contractsOf_mem_choice_of_isCompetitiveEquilibrium`). Along such a trail, every contract must
  then be sold above `p`, so the last buyer would keep its contracts.

Public helpers: `Involves`, `IsOutcome`, `outcomeOf`, `contractsOf`, `transferAt`,
`priceTransfers`, `transfers`, `utility`, `IsCandidate`, `choice`, `IsIndividuallyRational`,
`IsTrail`, `AlongTrail`, `LocallyBlocks`, `LocallyImproves`, `IsTrailStable`, `tradesOf`, `demand`,
`IsCompetitiveEquilibrium`, `IsCompetitiveEquilibriumOutcome`, `NoBetterThan`, `ofValuation`,
`mem_outcomeOf`, `isOutcome_outcomeOf`, `contractsOf_outcomeOf`, `transfers_of_mem`,
`transfers_of_notMem`, `image_fst_outcomeOf`, `utility_outcomeOf`, `util_mono`, `transferAt_le`,
`utility_le_of_noBetterThan`, `contractsOf_mem_choice_of_isCompetitiveEquilibrium`,
`not_locallyImproves_of_isCompetitiveEquilibrium`, `LocallyBlocks.locallyImproves` and
`continuous_add_coe`.

## References

* T. Fleiner, R. Jagadeesan, Z. Jankó and A. Teytelboym, *Trading Networks with Frictions*,
  Econometrica 87(5) (2019), 1633–1661
  (the version read: KRTK-KTI Working Paper 2020/8, Sections 2 and 5 and Appendix E.1).
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.TradingNetwork

open Finset

/-- **Trading networks with imperfectly transferable utility.** There are finitely many firms `F`
and trades `Ω`; the structure takes any types, and the notions that use finitely many trades, the
demand and competitive equilibrium, assume `Fintype Ω`. Each trade `ω` has a seller `s(ω)` and a
buyer `b(ω)`. A contract `(ω, p_ω) : Ω × ℝ` is a trade at a price, `τ(Y)` is the set of trades of a
set `Y` of contracts, and `Y` is an outcome if no trade appears in two of its contracts
(`IsOutcome`). Firm `f` has a utility `u_f(Ξ, t) ∈ ℝ ∪ {-∞}` of a set `Ξ ⊆ Ω_f` of its trades and
the transfers `t ∈ ℝ^{Ω_f}` it receives on its trades, continuous in `t`, with
`u_f(Ξ, t) ≤ u_f(Ξ, t')` for `t ≤ t'`, `t ≠ t'`, and equality only when `u_f(Ξ, t) = -∞`, and with
`u_f(∅, 0)` finite; with `u_f(Ξ, t) = v_f(Ξ) + ∑_{ω ∈ Ω_f} t_ω` this is the model with transferable
utility (`ofValuation`). A firm receives `p_ω` on a realized sale, pays `p_ω` on a realized
purchase, and receives nothing on a trade not realized (`priceTransfers`, `transfers`). Its demand
`D_f(p)` is the set of `Ξ ⊆ Ω_f` maximizing `u_f` of `Ξ` and these transfers (`demand`), its utility
`U_f(Y)` for an outcome `Y ⊆ X_f` is `u_f` of the trades of `Y` and of the transfers they give `f`
(`utility`), and its choice `C_f(Y)` is the set of outcomes `Z ⊆ Y` maximizing `U_f(Z)` (`choice`).
Beside it:
* an arrangement `[Ξ; p]` is a competitive equilibrium if `Ξ_f ∈ D_f(p_{Ω_f})` for every firm `f`
  (`IsCompetitiveEquilibrium`), and `A` is a competitive equilibrium outcome if
  `A = κ([Ξ; p])` for such an equilibrium (`IsCompetitiveEquilibriumOutcome`);
* an outcome `A` is individually rational if `A_f ∈ C_f(A_f)` for every `f`
  (`IsIndividuallyRational`);
* a trail is a sequence of contracts `(x_1, …, x_n)` with `b(x_i) = s(x_{i+1})` for
  `1 ≤ i ≤ n - 1` (`IsTrail`), and a trail `(z_1, …, z_n)` of contracts outside `A` locally blocks
  `A` if every `Y ∈ C_{f_1}(A_{f_1} ∪ {z_1})` contains `z_1`, where `f_1 = s(z_1)`, every
  `Y ∈ C_{f_{i+1}}(A_{f_{i+1}} ∪ {z_i, z_{i+1}})` contains `z_i` and `z_{i+1}`, where
  `f_{i+1} = b(z_i) = s(z_{i+1})`, and every `Y ∈ C_{f_{n+1}}(A_{f_{n+1}} ∪ {z_n})` contains `z_n`,
  where `f_{n+1} = b(z_n)` (`LocallyBlocks`);
* an outcome is trail-stable if it is individually rational and no trail locally blocks it
  (`IsTrailStable`).

The requirement `s(ω) ≠ b(ω)` is introduced here, for the transfers of a trade, which its seller
receives and its buyer pays.

Source: T. Fleiner, R. Jagadeesan, Z. Jankó and A. Teytelboym, *Trading Networks with Frictions*,
Econometrica 87(5) (2019), 1633–1661; numbering of KRTK-KTI Working Paper 2020/8 (the version
read): Sections 2.1–2.3 and Definition 1, and Section 5, Definitions 2–4, whose Definition 4 asks
instead that no firm of the trail keep just its contracts of `A` among those choices. -/
structure ITUTradingNetwork (F Ω : Type*) [DecidableEq F] where
  /-- The seller `s(ω)` of each trade. -/
  seller : Ω → F
  /-- The buyer `b(ω)` of each trade. -/
  buyer : Ω → F
  /-- No firm trades with itself. -/
  seller_ne_buyer : ∀ ω, seller ω ≠ buyer ω
  /-- The utility `u_f(Ξ, t)` of each firm `f` for a set `Ξ` of trades and the transfers `t` it
  receives on its trades. -/
  util : F → Finset Ω → (Ω → ℝ) → EReal
  /-- Utilities are real or `-∞`. -/
  util_ne_top : ∀ f Ξ t, util f Ξ t ≠ ⊤
  /-- A utility depends only on the firm's own trades. -/
  util_filter : ∀ f Ξ t, util f Ξ t = util f (Ξ.filter fun ω => seller ω = f ∨ buyer ω = f) t
  /-- A utility depends only on the transfers on the firm's own trades. -/
  util_congr : ∀ f Ξ t t', (∀ ω, seller ω = f ∨ buyer ω = f → t ω = t' ω) →
    util f Ξ t = util f Ξ t'
  /-- Utilities are continuous in the transfers. -/
  continuous_util : ∀ f Ξ, Continuous (util f Ξ)
  /-- Utilities increase with the transfers, strictly where they are finite. -/
  util_lt : ∀ f Ξ t t', (∀ ω, seller ω = f ∨ buyer ω = f → t ω ≤ t' ω) →
    (∃ ω, (seller ω = f ∨ buyer ω = f) ∧ t ω < t' ω) → util f Ξ t < util f Ξ t' ∨ util f Ξ t = ⊥
  /-- No trades and no transfers have a finite utility. -/
  util_empty_ne_bot : ∀ f, util f ∅ 0 ≠ ⊥

namespace ITUTradingNetwork

variable {F Ω : Type*} [DecidableEq F] (N : ITUTradingNetwork F Ω)

-- Firm `f` is the seller or the buyer of the trade `ω`.
def Involves (f : F) (ω : Ω) : Prop := N.seller ω = f ∨ N.buyer ω = f

-- Whether a firm takes part in a trade is decidable.
instance (f : F) : DecidablePred (N.Involves f) := fun _ => instDecidableOr

-- A set of contracts `(ω, p_ω)` is an outcome if no trade appears in two of its contracts.
def IsOutcome (Y : Set (Ω × ℝ)) : Prop := Set.InjOn Prod.fst Y

-- The outcome `κ([Ξ; p])` of the arrangement `[Ξ; p]`: the trades of `Ξ` at the prices `p`.
noncomputable def outcomeOf [DecidableEq Ω] (Ξ : Finset Ω) (p : Ω → ℝ) : Finset (Ω × ℝ) :=
  Ξ.image fun ω => (ω, p ω)

variable [DecidableEq Ω]

-- The contracts `Y_f` of `Y` in which `f` is the buyer or the seller.
def contractsOf (f : F) (Y : Finset (Ω × ℝ)) : Finset (Ω × ℝ) :=
  Y.filter fun y => N.Involves f y.1

-- The transfer `f` receives on the trade `ω` at the price `q`: `q` as its seller, `-q` as its
-- buyer, and `0` if it takes no part in `ω`.
def transferAt (f : F) (ω : Ω) (q : ℝ) : ℝ :=
  if N.seller ω = f then q else if N.buyer ω = f then -q else 0

-- The transfers `(p_{Ξ_{f→}}, (-p)_{Ξ_{→f}}, 0_{Ω_f \ Ξ})` that `f` receives when the trades `Ξ`
-- are realized at the prices `p`.
def priceTransfers (f : F) (Ξ : Finset Ω) (p : Ω → ℝ) : Ω → ℝ := fun ω =>
  if ω ∈ Ξ then N.transferAt f ω (p ω) else 0

-- The transfers that `f` receives on the contracts of an outcome `Y`, `0` on the trades not in `Y`.
def transfers (f : F) (Y : Finset (Ω × ℝ)) : Ω → ℝ := fun ω =>
  ∑ y ∈ Y with y.1 = ω, N.transferAt f ω y.2

-- The utility `U_f(Y)` of an outcome `Y`: `u_f` of its trades and of the transfers it gives `f`.
noncomputable def utility (f : F) (Y : Finset (Ω × ℝ)) : EReal :=
  N.util f (Y.image Prod.fst) (N.transfers f Y)

-- `Z` is an outcome of contracts of `Y` involving `f`: the sets among which `f` chooses.
def IsCandidate (f : F) (Y : Set (Ω × ℝ)) (Z : Finset (Ω × ℝ)) : Prop :=
  (↑Z ⊆ Y ∧ ∀ z ∈ Z, N.Involves f z.1) ∧ IsOutcome (↑Z : Set (Ω × ℝ))

-- The choice correspondence `C_f(Y)`: the outcomes `Z ⊆ Y_f` maximizing `U_f(Z)`.
def choice (f : F) (Y : Set (Ω × ℝ)) : Set (Finset (Ω × ℝ)) :=
  {Z | N.IsCandidate f Y Z ∧ ∀ W, N.IsCandidate f Y W → N.utility f W ≤ N.utility f Z}

-- Individual rationality: `A_f ∈ C_f(A_f)` for every firm `f`.
def IsIndividuallyRational (A : Finset (Ω × ℝ)) : Prop :=
  ∀ f, N.contractsOf f A ∈ N.choice f ↑(N.contractsOf f A)

-- A trail: a nonempty sequence of contracts in which the buyer of each is the seller of the next.
def IsTrail (l : List (Ω × ℝ)) : Prop :=
  l ≠ [] ∧ l.IsChain fun x y => N.buyer x.1 = N.seller y.1

-- A condition `P f S` holds along the trail `l` at every firm `f` it passes, offered the contracts
-- `S` of the trail there: the seller of the first contract, the buyer of each contract that sells
-- the next one, and the buyer of the last contract.
def AlongTrail (P : F → Finset (Ω × ℝ) → Prop) (l : List (Ω × ℝ)) : Prop :=
  ∃ h : N.IsTrail l, P (N.seller (l.head h.1).1) {l.head h.1} ∧
    l.IsChain (fun z z' => P (N.buyer z.1) {z, z'}) ∧ P (N.buyer (l.getLast h.1).1) {l.getLast h.1}

-- The trail `l` of contracts outside `A` locally blocks `A`: every firm it passes chooses the
-- trail's contracts there, together with any of its contracts in `A`, in every choice.
def LocallyBlocks (A : Finset (Ω × ℝ)) (l : List (Ω × ℝ)) : Prop :=
  (∀ z ∈ l, z ∉ A) ∧
    N.AlongTrail (fun f S => ∀ Y ∈ N.choice f ↑(N.contractsOf f A ∪ S), S ⊆ Y) l

-- The trail `l` locally improves on `A`: no firm it passes keeps just its contracts in `A` among
-- its choices from them and the trail's contracts there.
def LocallyImproves (A : Finset (Ω × ℝ)) (l : List (Ω × ℝ)) : Prop :=
  N.AlongTrail (fun f S => N.contractsOf f A ∉ N.choice f ↑(N.contractsOf f A ∪ S)) l

-- Trail stability: an individually rational outcome that no trail locally blocks.
def IsTrailStable (A : Finset (Ω × ℝ)) : Prop :=
  IsOutcome (↑A : Set (Ω × ℝ)) ∧ N.IsIndividuallyRational A ∧ ∀ l, ¬ N.LocallyBlocks A l

variable [Fintype Ω]

-- The trades `Ω_f` of `f`.
def tradesOf (f : F) : Finset Ω := univ.filter (N.Involves f)

-- The demand correspondence `D_f(p)`: the sets `Ξ ⊆ Ω_f` maximizing
-- `u_f(Ξ, (p_{Ξ_{f→}}, (-p)_{Ξ_{→f}}, 0_{Ω_f \ Ξ}))`.
def demand (f : F) (p : Ω → ℝ) : Set (Finset Ω) :=
  {Ξ | Ξ ⊆ N.tradesOf f ∧
    ∀ Φ ⊆ N.tradesOf f, N.util f Φ (N.priceTransfers f Φ p) ≤ N.util f Ξ (N.priceTransfers f Ξ p)}

-- A competitive equilibrium: an arrangement `[Ξ; p]` with `Ξ_f ∈ D_f(p)` for every firm `f`.
def IsCompetitiveEquilibrium (Ξ : Finset Ω) (p : Ω → ℝ) : Prop :=
  ∀ f, Ξ.filter (N.Involves f) ∈ N.demand f p

-- A competitive equilibrium outcome: the outcome `κ([Ξ; p])` of a competitive equilibrium.
def IsCompetitiveEquilibriumOutcome (A : Finset (Ω × ℝ)) : Prop :=
  ∃ Ξ p, N.IsCompetitiveEquilibrium Ξ p ∧ A = outcomeOf Ξ p

/-! ### Basic facts -/

variable {N}

omit [DecidableEq Ω] [Fintype Ω] in
-- The contracts of `κ([Ξ; p])` are those of the trades of `Ξ` at their prices in `p`.
theorem mem_outcomeOf [DecidableEq Ω] {Ξ : Finset Ω} {p : Ω → ℝ} {z : Ω × ℝ} :
    z ∈ outcomeOf Ξ p ↔ z.1 ∈ Ξ ∧ z.2 = p z.1 := by
  constructor
  · rintro hz
    obtain ⟨ω, hω, rfl⟩ := mem_image.1 hz
    exact ⟨hω, rfl⟩
  · rintro ⟨h1, h2⟩
    exact mem_image.2 ⟨z.1, h1, Prod.ext rfl h2.symm⟩

omit [Fintype Ω] in
-- The outcome of an arrangement is an outcome.
theorem isOutcome_outcomeOf (Ξ : Finset Ω) (p : Ω → ℝ) :
    IsOutcome (↑(outcomeOf Ξ p) : Set (Ω × ℝ)) := fun x hx y hy hxy => by
  have hx' := mem_outcomeOf.1 (mem_coe.1 hx)
  have hy' := mem_outcomeOf.1 (mem_coe.1 hy)
  exact Prod.ext hxy (by rw [hx'.2, hy'.2, hxy])

omit [Fintype Ω] in
-- A firm's contracts of `κ([Ξ; p])` are the outcome of its trades of `Ξ`.
theorem contractsOf_outcomeOf (f : F) (Ξ : Finset Ω) (p : Ω → ℝ) :
    N.contractsOf f (outcomeOf Ξ p) = outcomeOf (Ξ.filter (N.Involves f)) p := by
  ext z
  simp only [contractsOf, mem_filter, mem_outcomeOf]
  tauto

omit [Fintype Ω] in
-- The transfers of an outcome at its contract `y` are those of `y`.
theorem transfers_of_mem {Y : Finset (Ω × ℝ)} (hY : IsOutcome (↑Y : Set (Ω × ℝ))) (f : F)
    {y : Ω × ℝ} (hy : y ∈ Y) : N.transfers f Y y.1 = N.transferAt f y.1 y.2 := by
  have : Y.filter (fun x => x.1 = y.1) = {y} := by
    ext x
    simp only [mem_filter, mem_singleton]
    exact ⟨fun h => hY (mem_coe.2 h.1) (mem_coe.2 hy) h.2, fun h => by subst h; exact ⟨hy, rfl⟩⟩
  simp only [transfers, this, sum_singleton]

omit [Fintype Ω] in
-- The transfers of an outcome vanish off its trades.
theorem transfers_of_notMem {Y : Finset (Ω × ℝ)} (f : F) {ω : Ω} (hω : ω ∉ Y.image Prod.fst) :
    N.transfers f Y ω = 0 := by
  have : Y.filter (fun x => x.1 = ω) = ∅ := filter_eq_empty_iff.2 fun x hx h =>
    hω (mem_image.2 ⟨x, hx, h⟩)
  simp only [transfers, this, sum_empty]

omit [Fintype Ω] in
-- The trades of `κ([Ξ; p])` are `Ξ`.
theorem image_fst_outcomeOf (Ξ : Finset Ω) (p : Ω → ℝ) :
    (outcomeOf Ξ p).image Prod.fst = Ξ := by
  ext ω
  simp only [mem_image, mem_outcomeOf]
  exact ⟨fun ⟨z, hz, h⟩ => h ▸ hz.1, fun h => ⟨(ω, p ω), ⟨h, rfl⟩, rfl⟩⟩

omit [Fintype Ω] in
-- The utility of the outcome of an arrangement.
theorem utility_outcomeOf (f : F) (Ξ : Finset Ω) (p : Ω → ℝ) :
    N.utility f (outcomeOf Ξ p) = N.util f Ξ (N.priceTransfers f Ξ p) := by
  rw [utility, image_fst_outcomeOf]
  congr 1
  funext ω
  by_cases hω : ω ∈ Ξ
  · have := transfers_of_mem (N := N) (isOutcome_outcomeOf Ξ p) f
      (y := (ω, p ω)) (mem_outcomeOf.2 ⟨hω, rfl⟩)
    simp only [priceTransfers, hω, ↓reduceIte]
    exact this
  · simp only [priceTransfers, hω, ↓reduceIte]
    exact transfers_of_notMem f (by rwa [image_fst_outcomeOf])

omit [DecidableEq Ω] [Fintype Ω] in
-- Utilities increase weakly with the transfers on the firm's trades.
theorem util_mono {f : F} {Ξ : Finset Ω} {t t' : Ω → ℝ}
    (h : ∀ ω, N.Involves f ω → t ω ≤ t' ω) : N.util f Ξ t ≤ N.util f Ξ t' := by
  by_cases hlt : ∃ ω, N.Involves f ω ∧ t ω < t' ω
  · rcases N.util_lt f Ξ t t' h hlt with h' | h'
    · exact h'.le
    · rw [h']
      exact bot_le
  · exact (N.util_congr f Ξ t t' fun ω hω =>
      le_antisymm (h ω hω) (not_lt.1 fun h' => hlt ⟨ω, hω, h'⟩)).le

-- The contract `y` is no better for `f` than its trade at the price `p`: as its seller it sells at
-- most at `p`, and as its buyer it buys at least at `p`.
def NoBetterThan (f : F) (p : Ω → ℝ) (y : Ω × ℝ) : Prop :=
  (N.seller y.1 = f → y.2 ≤ p y.1) ∧ (N.buyer y.1 = f → p y.1 ≤ y.2)

omit [DecidableEq Ω] [Fintype Ω] in
-- A contract no better than `p` gives at most the transfer of its trade at `p`.
theorem transferAt_le {f : F} {p : Ω → ℝ} {y : Ω × ℝ} (hy : N.NoBetterThan f p y) :
    N.transferAt f y.1 y.2 ≤ N.transferAt f y.1 (p y.1) := by
  unfold transferAt
  split_ifs with hs hb
  · exact hy.1 hs
  · exact neg_le_neg (hy.2 hb)
  · exact le_rfl

omit [Fintype Ω] in
-- An outcome no better than the prices `p` gives `f` at most the utility of its trades at `p`.
theorem utility_le_of_noBetterThan {f : F} {p : Ω → ℝ} {Y : Finset (Ω × ℝ)}
    (hY : IsOutcome (↑Y : Set (Ω × ℝ))) (h : ∀ y ∈ Y, N.NoBetterThan f p y) :
    N.utility f Y ≤ N.util f (Y.image Prod.fst) (N.priceTransfers f (Y.image Prod.fst) p) := by
  refine util_mono fun ω _ => ?_
  by_cases hω : ω ∈ Y.image Prod.fst
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hω
    simp only [priceTransfers, hω, ↓reduceIte]
    rw [transfers_of_mem hY f hy]
    exact transferAt_le (h y hy)
  · simp only [priceTransfers, hω, ↓reduceIte]
    rw [transfers_of_notMem f hω]

/-! ### Competitive equilibrium outcomes -/

-- At a competitive equilibrium `[Ξ; p]`, offered contracts no better than `p`, a firm keeps its
-- contracts of `κ([Ξ; p])` among its choices.
theorem contractsOf_mem_choice_of_isCompetitiveEquilibrium {Ξ : Finset Ω} {p : Ω → ℝ}
    (h : N.IsCompetitiveEquilibrium Ξ p) (f : F) {S : Finset (Ω × ℝ)}
    (hS : ∀ y ∈ S, N.NoBetterThan f p y) :
    N.contractsOf f (outcomeOf Ξ p) ∈ N.choice f ↑(N.contractsOf f (outcomeOf Ξ p) ∪ S) := by
  have hA : IsOutcome (↑(N.contractsOf f (outcomeOf Ξ p)) : Set (Ω × ℝ)) :=
    (isOutcome_outcomeOf Ξ p).mono (coe_subset.2 (filter_subset _ _))
  refine ⟨⟨⟨coe_subset.2 subset_union_left, fun z hz => (mem_filter.1 hz).2⟩, hA⟩,
    fun W hW => ?_⟩
  have hno : ∀ w ∈ W, N.NoBetterThan f p w := fun w hw => by
    rcases mem_union.1 (mem_coe.1 (hW.1.1 (mem_coe.2 hw))) with hw' | hw'
    · have := (mem_outcomeOf.1 (mem_filter.1 hw').1).2
      exact ⟨fun _ => this.le, fun _ => this.ge⟩
    · exact hS w hw'
  have hsub : W.image Prod.fst ⊆ N.tradesOf f := fun ω hω => by
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hω
    exact mem_filter.2 ⟨mem_univ _, hW.1.2 w hw⟩
  refine (utility_le_of_noBetterThan hW.2 hno).trans ?_
  rw [contractsOf_outcomeOf, utility_outcomeOf]
  exact (h f).2 _ hsub

omit [DecidableEq F] in
-- Two chains on the same list make a chain of the conjunction.
private theorem isChain_and {α : Type*} {R S : α → α → Prop} :
    ∀ {l : List α}, l.IsChain R → l.IsChain S → l.IsChain fun a b => R a b ∧ S a b
  | [], _, _ => .nil
  | [_], _, _ => .singleton _
  | _ :: _ :: _, hR, hS => by
    rw [List.isChain_cons_cons] at hR hS ⊢
    exact ⟨⟨hR.1, hS.1⟩, isChain_and hR.2 hS.2⟩

omit [DecidableEq F] in
-- Along a chain `R`, a property `Q` that `R` carries forward passes from the first element to the
-- last.
private theorem isChain_getLast {α : Type*} {R : α → α → Prop} {Q : α → Prop}
    (hstep : ∀ a b, R a b → Q a → Q b) :
    ∀ (l : List α) (hl : l ≠ []), l.IsChain R → Q (l.head hl) → Q (l.getLast hl)
  | [_], _, _, ha => ha
  | a :: b :: l, _, hc, ha => by
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast_cons (List.cons_ne_nil b l)]
    exact isChain_getLast hstep (b :: l) (List.cons_ne_nil b l) hc.2 (hstep a b hc.1 ha)

-- No trail locally improves on a competitive equilibrium outcome: along it, every contract would
-- have to be priced above `p`, but its last buyer would then keep its contracts.
theorem not_locallyImproves_of_isCompetitiveEquilibrium {Ξ : Finset Ω} {p : Ω → ℝ}
    (h : N.IsCompetitiveEquilibrium Ξ p) (l : List (Ω × ℝ)) :
    ¬ N.LocallyImproves (outcomeOf Ξ p) l := by
  rintro ⟨⟨hne, hlink⟩, hfirst, hchain, hlast⟩
  -- the seller of the first contract sells it above `p`
  have h1 : p (l.head hne).1 < (l.head hne).2 := by
    refine not_le.1 fun hle => hfirst (contractsOf_mem_choice_of_isCompetitiveEquilibrium h _
      fun y hy => ?_)
    rw [mem_singleton] at hy
    subst hy
    exact ⟨fun _ => hle, fun hb => absurd hb.symm (N.seller_ne_buyer _)⟩
  -- each firm that buys a contract above `p` sells the next one above `p`
  have hlast' : p (l.getLast hne).1 < (l.getLast hne).2 := by
    refine isChain_getLast (Q := fun z => p z.1 < z.2) ?_ l hne (isChain_and hchain hlink) h1
    rintro z z' ⟨hzz, hl⟩ hz
    refine not_le.1 fun hle => hzz (contractsOf_mem_choice_of_isCompetitiveEquilibrium h _
      fun y hy => ?_)
    rcases mem_insert.1 hy with rfl | hy
    · exact ⟨fun hs => absurd hs (N.seller_ne_buyer _), fun _ => hz.le⟩
    · rw [mem_singleton] at hy
      subst hy
      exact ⟨fun _ => hle, fun hb => absurd (hl.symm.trans hb.symm) (N.seller_ne_buyer _)⟩
  -- and the last buyer then keeps its contracts
  refine hlast (contractsOf_mem_choice_of_isCompetitiveEquilibrium h _ fun y hy => ?_)
  rw [mem_singleton] at hy
  subst hy
  exact ⟨fun hs => absurd hs (N.seller_ne_buyer _), fun _ => hlast'.le⟩

omit [Fintype Ω] in
-- If a trail locally blocks `A`, it locally improves on `A`: a firm that keeps just its contracts
-- in `A` among its choices does not choose the trail's contracts in all of them.
theorem LocallyBlocks.locallyImproves {A : Finset (Ω × ℝ)} {l : List (Ω × ℝ)}
    (h : N.LocallyBlocks A l) : N.LocallyImproves A l := by
  obtain ⟨hnot, htrail, hfirst, hchain, hlast⟩ := h
  have key : ∀ (f : F) (S : Finset (Ω × ℝ)), S.Nonempty → (∀ z ∈ S, z ∉ A) →
      (∀ Y ∈ N.choice f ↑(N.contractsOf f A ∪ S), S ⊆ Y) →
      N.contractsOf f A ∉ N.choice f ↑(N.contractsOf f A ∪ S) := fun f S hS hSA hY hA => by
    obtain ⟨z, hz⟩ := hS
    exact hSA z hz (mem_filter.1 (hY _ hA hz)).1
  refine ⟨htrail, key _ _ (singleton_nonempty _) (fun z hz => ?_) hfirst, ?_,
    key _ _ (singleton_nonempty _) (fun z hz => ?_) hlast⟩
  · rw [mem_singleton] at hz
    subst hz
    exact hnot _ (List.head_mem _)
  · refine hchain.imp_of_mem_imp fun a b ha hb hab =>
      key _ _ (insert_nonempty _ _) (fun z hz => ?_) hab
    rcases mem_insert.1 hz with rfl | hz
    · exact hnot _ ha
    · rw [mem_singleton] at hz
      subst hz
      exact hnot _ hb
  · rw [mem_singleton] at hz
    subst hz
    exact hnot _ (List.getLast_mem _)

/-- **Competitive equilibrium outcomes are trail-stable.** In a trading network with imperfectly
transferable utility, every competitive equilibrium outcome is trail-stable. No full
substitutability or other condition on the utility functions is needed.

Source's version: Fleiner et al. state it for their local blocking, in which no firm of the trail
keeps just its contracts of the outcome among its choices; the proof here shows that no such trail
exists (`not_locallyImproves_of_isCompetitiveEquilibrium`), and every locally blocking trail is one
(`LocallyBlocks.locallyImproves`).

Source: T. Fleiner, R. Jagadeesan, Z. Jankó and A. Teytelboym, *Trading Networks with Frictions*,
Econometrica 87(5) (2019), 1633–1661
(the version read: KRTK-KTI Working Paper 2020/8, Section 5.2, Theorem 2, and Appendix E.1). -/
theorem IsCompetitiveEquilibriumOutcome.isTrailStable {A : Finset (Ω × ℝ)}
    (h : N.IsCompetitiveEquilibriumOutcome A) : N.IsTrailStable A := by
  obtain ⟨Ξ, p, hce, rfl⟩ := h
  refine ⟨isOutcome_outcomeOf Ξ p, fun f => ?_, fun l hl =>
    not_locallyImproves_of_isCompetitiveEquilibrium hce l hl.locallyImproves⟩
  have := contractsOf_mem_choice_of_isCompetitiveEquilibrium hce f (S := ∅) (by simp)
  rwa [union_empty] at this

/-! ### Transferable utility -/

omit [DecidableEq F] [DecidableEq Ω] [Fintype Ω] in
-- Adding a continuous real function to an extended real other than `⊤` is continuous.
theorem continuous_add_coe {X : Type*} [TopologicalSpace X] {x : EReal} (hx : x ≠ ⊤)
    {g : X → ℝ} (hg : Continuous g) : Continuous fun a => x + (g a : EReal) := by
  induction x using EReal.rec with
  | bot => simpa only [EReal.bot_add] using continuous_const
  | coe r =>
    have : (fun a => (r : EReal) + (g a : EReal)) = fun a => ((r + g a : ℝ) : EReal) :=
      funext fun a => (EReal.coe_add r (g a)).symm
    rw [this]
    exact continuous_coe_real_ereal.comp (continuous_const.add hg)
  | top => exact absurd rfl hx

omit [DecidableEq Ω] in
-- The network of quasilinear utilities `u_f(Ξ, t) = v_f(Ξ) + ∑_{ω ∈ Ω_f} t_ω`, for valuations
-- `v_f` that depend only on `f`'s trades, are never `⊤` and are finite at `∅`: the model with
-- transferable utility.
noncomputable def ofValuation (seller buyer : Ω → F) (hsb : ∀ ω, seller ω ≠ buyer ω)
    (v : F → Finset Ω → EReal)
    (hv : ∀ f Ξ, v f Ξ = v f (Ξ.filter fun ω => seller ω = f ∨ buyer ω = f))
    (hv_top : ∀ f Ξ, v f Ξ ≠ ⊤) (hv_bot : ∀ f, v f ∅ ≠ ⊥) : ITUTradingNetwork F Ω where
  seller := seller
  buyer := buyer
  seller_ne_buyer := hsb
  util f Ξ t := v f Ξ + ((∑ ω ∈ univ.filter (fun ω => seller ω = f ∨ buyer ω = f), t ω : ℝ) : EReal)
  util_ne_top f Ξ t := EReal.add_ne_top (hv_top f Ξ) (EReal.coe_ne_top _)
  util_filter f Ξ t := by rw [← hv f Ξ]
  util_congr f Ξ t t' h := by
    congr 2
    exact sum_congr rfl fun ω hω => h ω (mem_filter.1 hω).2
  continuous_util f Ξ :=
    continuous_add_coe (hv_top f Ξ) (continuous_finsetSum _ fun ω _ => continuous_apply ω)
  util_lt f Ξ t t' hle hlt := by
    have hsum : ∑ ω ∈ univ.filter (fun ω => seller ω = f ∨ buyer ω = f), t ω <
        ∑ ω ∈ univ.filter (fun ω => seller ω = f ∨ buyer ω = f), t' ω := by
      obtain ⟨ω, hω, hlt'⟩ := hlt
      exact sum_lt_sum (fun ω hω' => hle ω (mem_filter.1 hω').2)
        ⟨ω, mem_filter.2 ⟨mem_univ _, hω⟩, hlt'⟩
    have htop := hv_top f Ξ
    generalize v f Ξ = x at htop ⊢
    induction x using EReal.rec with
    | bot => exact Or.inr (EReal.bot_add _)
    | coe r =>
      left
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith
    | top => exact absurd rfl htop
  util_empty_ne_bot f := by simpa using hv_bot f

end ITUTradingNetwork

end MathlibExt.GameTheory.Matching.TradingNetwork
