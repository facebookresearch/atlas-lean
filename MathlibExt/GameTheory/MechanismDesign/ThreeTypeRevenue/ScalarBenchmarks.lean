/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import MathlibExt.GameTheory.MechanismDesign.ThreeTypeRevenue.TwoBidder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Scalar benchmark auctions for the two-bidder capstone

A separate sale is an arbitrary scalar auction for each item using only its pair of bids.
A bundle sale is an arbitrary scalar auction of the whole grand bundle. In both cases allocation
probabilities and expected transfers are real numbers, and individual rationality is required
conditional on the rival report, not merely in the interim. Every randomized benchmark with
real expected transfers gives such rules. The proof uses only finite DSIC rows on the actual
bid supports; it does not extend discrete mechanisms to an interval or assume payment bounds.

`srev` and `brev` are the suprema of the revenues of these two classes. Both are at most `97/32`,
and the physical mechanism exceeds both by at least `101/1024`. Whether `97/32` is attained is not
claimed, and neither bound concerns unrestricted two-bidder optimal revenue.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.ThreeTypeRevenue

/-- Expected allocations and transfers for an indivisible scalar object. -/
structure ScalarAuction (A B : Type) where
  /-- Winning probabilities as functions of the two scalar bids. -/
  alloc : A → B → Bidder → ℝ
  /-- Expected payments as functions of the two scalar bids; subsidies are allowed. -/
  pay : A → B → Bidder → ℝ
  /-- Each bidder's winning probability is nonnegative. -/
  nonneg : ∀ a b i, 0 ≤ alloc a b i
  /-- The object can be delivered at most once. -/
  capacity : ∀ a b, alloc a b .first + alloc a b .second ≤ 1

/-- The two scalar report spaces in profile notation. -/
abbrev ScalarReports (A B : Type) : Bidder → Type
  | .first => A
  | .second => B

/-- The existing direct DSIC predicate on the expected scalar outcomes. -/
def ScalarAuction.DSIC {A B : Type} (M : ScalarAuction A B) (v : A → ℝ) (w : B → ℝ) : Prop :=
  IsDominantStrategyIncentiveCompatible (Θ := ScalarReports A B)
    (O := (Bidder → ℝ) × (Bidder → ℝ))
    (fun i t o ↦ (match i with | .first => v t | .second => w t) * o.1 i - o.2 i)
    (fun b ↦ (M.alloc (b .first) (b .second), M.pay (b .first) (b .second)))

/-- At each scalar report pair, every bidder's truthful expected surplus is nonnegative. -/
def ScalarAuction.IR {A B : Type} (M : ScalarAuction A B) (v : A → ℝ) (w : B → ℝ) : Prop :=
  ∀ a b, (0 : ℝ) ≤ v a * M.alloc a b .first - M.pay a b .first ∧
    (0 : ℝ) ≤ w b * M.alloc a b .second - M.pay a b .second

private theorem ScalarAuction.alloc_le_one {A B : Type} (M : ScalarAuction A B) (a : A) (b : B)
    (i : Bidder) : M.alloc a b i ≤ 1 := by
  cases i
  · linarith only [M.capacity a b, M.nonneg a b .second]
  · linarith only [M.capacity a b, M.nonneg a b .first]

private theorem ScalarAuction.first_ic {A B : Type} {M : ScalarAuction A B}
    {v : A → ℝ} {w : B → ℝ} (h : M.DSIC v w) (a a' : A) (b : B) :
    v a * M.alloc a' b .first - M.pay a' b .first ≤
      v a * M.alloc a b .first - M.pay a b .first := by
  let bids : ∀ i, ScalarReports A B i := fun i ↦ match i with
    | .first => a
    | .second => b
  have hrow := h .first bids a'
  change v a * M.alloc (Function.update bids .first a' .first)
      (Function.update bids .first a' .second) .first -
    M.pay (Function.update bids .first a' .first) (Function.update bids .first a' .second) .first ≤
    v a * M.alloc a b .first - M.pay a b .first at hrow
  simpa only [Function.update_self, Function.update_of_ne (by decide :
    Bidder.second ≠ Bidder.first), bids] using hrow

private theorem ScalarAuction.second_pay_le_value {A B : Type} {M : ScalarAuction A B}
    {v : A → ℝ} {w : B → ℝ} (h : M.IR v w) (a : A) (b : B) (hw : 0 ≤ w b) :
    M.pay a b .second ≤ w b := by
  have hir := (h a b).2
  have hw' := mul_le_mul_of_nonneg_left (M.alloc_le_one a b .second) hw
  rw [mul_one] at hw'
  linarith only [hir, hw']

/-- The first bidder has the same three scalar support values on each item. -/
inductive ItemBid where
  | zero | two | three
  deriving DecidableEq

/-- The first bidder's scalar item value: `zero`, `two` and `three` mean `0`, `2` and `3`. -/
noncomputable def itemBidValue : ItemBid → ℝ
  | .zero => 0
  | .two => 2
  | .three => 3

/-- The first buyer's item report retains only the value of the given good. -/
def firstItemBid : Item → BuyerType → ItemBid
  | .first, .left | .second, .right => .two
  | .first, .right | .second, .left => .zero
  | _, .high => .three

/-- The first bidder's scalar item report equals its singleton value. -/
theorem itemBidValue_firstItemBid (j : Item) (t : BuyerType) :
    itemBidValue (firstItemBid j t) = value t j := by
  cases j <;> cases t <;> rfl

/-- The second bidder's scalar item value: a report of `false` means `0`, and `true` means
`1/32`. -/
noncomputable def bitValue (b : Bool) : ℝ := indicator b / 32

/-- A benchmark component for one item takes only the item bids. -/
abbrev ItemAuction := ScalarAuction ItemBid Bool

/-- The first buyer bids `2` for a low type and `6` for its high type on the grand bundle. -/
def firstBundleBid : BuyerType → Bool
  | .high => true
  | _ => false

/-- The first bidder's scalar bundle value: a report of `false` means `2`, and `true` means `6`. -/
noncomputable def firstBundleValue (b : Bool) : ℝ := if b then 6 else 2

/-- The first buyer's scalar bundle bid is its sum of singleton values. -/
theorem firstBundleValue_firstBundleBid (t : BuyerType) :
    firstBundleValue (firstBundleBid t) = value t .first + value t .second := by
  cases t <;> norm_num [firstBundleValue, firstBundleBid, value]

/-- A grand-bundle bid by buyer two reports just the number of high coordinates, `0`, `1`, or `2`.
In particular `(false,true)` and `(true,false)` give the same bid. -/
def secondBundleBid (s : SecondType) : Fin 3 :=
  if s.1 then (if s.2 then 2 else 1) else (if s.2 then 1 else 0)

/-- The second bidder's scalar bundle value: a count `n` of high coordinates means `n/32`. -/
noncomputable def secondBundleValue (n : Fin 3) : ℝ := (n.val : ℝ) / 32

/-- Only the sum of the singleton values is passed to the bundle benchmark. -/
theorem secondBundleValue_secondBundleBid (s : SecondType) :
    secondBundleValue (secondBundleBid s) = secondValue s .first + secondValue s .second := by
  rcases s with ⟨a, b⟩
  cases a <;> cases b <;>
    norm_num [secondBundleValue, secondBundleBid, secondValue, highBit, indicator]

/-- A benchmark auction of the indivisible grand bundle takes only scalar bundle bids. -/
abbrev BundleAuction := ScalarAuction Bool (Fin 3)

private theorem average_mono {f g : BuyerType → ℝ} (h : ∀ t, f t ≤ g t) :
    average f ≤ average g := by
  rw [average_eq, average_eq]
  linarith only [h .left, h .right, h .high]

private theorem secondAverage_mono {f g : SecondType → ℝ} (h : ∀ s, f s ≤ g s) :
    secondAverage f ≤ secondAverage g := by
  rw [secondAverage_eq, secondAverage_eq]
  linarith only [h (false, false), h (false, true), h (true, false), h (true, true)]

private theorem jointAverage_mono {f g : BuyerType → SecondType → ℝ} (h : ∀ t s, f t s ≤ g t s) :
    jointAverage f ≤ jointAverage g :=
  average_mono (fun t ↦ secondAverage_mono (h t))

private theorem jointAverage_add (f g : BuyerType → SecondType → ℝ) :
    jointAverage (fun t s ↦ f t s + g t s) = jointAverage f + jointAverage g := by
  simp only [jointAverage, average_eq, secondAverage_eq]
  ring

private theorem jointAverage_snd (f : SecondType → ℝ) :
    jointAverage (fun _ s ↦ f s) = secondAverage f := by
  simp only [jointAverage, average_eq]
  ring

/-- For every DSIC and IR item auction and every fixed rival report, the first bidder's expected
payment under its own marginal law, masses `1/4, 1/4, 1/2` on values `0, 2, 3`, is at most `3/2`.
The proof uses IR at `0` and `2`, the deviation from `3` to `2`, and capacity at `3`. -/
theorem item_slice_le (M : ItemAuction) (hic : M.DSIC itemBidValue bitValue)
    (hir : M.IR itemBidValue bitValue) (j : Item) (rival : Bool) :
    average (fun t ↦ M.pay (firstItemBid j t) rival .first) ≤ 3 / 2 := by
  have h₀ := (hir .zero rival).1
  have h₂ := (hir .two rival).1
  have h₃ := ScalarAuction.first_ic hic .three .two rival
  have hcap := M.alloc_le_one .three rival .first
  simp only [itemBidValue, zero_mul, zero_sub] at h₀ h₂ h₃
  rw [average_eq]
  cases j <;> simp only [firstItemBid] <;> linarith only [h₀, h₂, h₃, hcap]

/-- For every DSIC and IR bundle auction and every fixed rival report, the first bidder's expected
payment under its own marginal law, equal masses on bundle values `2` and `6`, is at most `3`.
The proof uses IR at `2`, the deviation from `6` to `2`, and feasibility at both reports. -/
theorem bundle_slice_le (M : BundleAuction) (hic : M.DSIC firstBundleValue secondBundleValue)
    (hir : M.IR firstBundleValue secondBundleValue) (rival : Fin 3) :
    average (fun t ↦ M.pay (firstBundleBid t) rival .first) ≤ 3 := by
  have h₂ := (hir false rival).1
  have h₆ := ScalarAuction.first_ic hic true false rival
  have hcap := M.alloc_le_one true rival .first
  have hnonneg := M.nonneg false rival .first
  change 0 ≤ 2 * M.alloc false rival .first - M.pay false rival .first at h₂
  change 6 * M.alloc false rival .first - M.pay false rival .first ≤
    6 * M.alloc true rival .first - M.pay true rival .first at h₆
  rw [average_eq]
  simp only [firstBundleBid]
  linarith only [h₂, h₆, hcap, hnonneg]

/-- For every DSIC and IR item auction, the first bidder's expected payment for that item, over
both independent buyers' types, is at most `3/2`. Independence lets the fixed-rival bound
`item_slice_le` be averaged over the rival's reports. -/
theorem item_first_le (j : Item) (M : ItemAuction) (hic : M.DSIC itemBidValue bitValue)
    (hir : M.IR itemBidValue bitValue) :
    jointAverage (fun t s ↦ M.pay (firstItemBid j t) (highBit s j) .first) ≤ 3 / 2 := by
  rw [jointAverage_flip]
  calc
    _ ≤ secondAverage (fun _ ↦ 3 / 2) :=
      secondAverage_mono (fun s ↦ item_slice_le M hic hir j (highBit s j))
    _ = _ := by norm_num [secondAverage_eq]

/-- For every DSIC and IR bundle auction, the first bidder's expected payment, over both
independent buyers' types, is at most `3`. Independence lets the fixed-rival bound
`bundle_slice_le` be averaged over the rival's reports. -/
theorem bundle_first_le (M : BundleAuction) (hic : M.DSIC firstBundleValue secondBundleValue)
    (hir : M.IR firstBundleValue secondBundleValue) :
    jointAverage (fun t s ↦ M.pay (firstBundleBid t) (secondBundleBid s) .first) ≤ 3 := by
  rw [jointAverage_flip]
  calc
    _ ≤ secondAverage (fun _ ↦ 3) :=
      secondAverage_mono (fun s ↦ bundle_slice_le M hic hir (secondBundleBid s))
    _ = _ := by norm_num [secondAverage_eq]

/-- IR and feasibility imply that buyer two cannot pay more than its item value in expectation,
so its ex-ante contribution to each scalar item auction is at most `1/64`. -/
theorem item_second_le (j : Item) (M : ItemAuction) (hir : M.IR itemBidValue bitValue) :
    jointAverage (fun t s ↦ M.pay (firstItemBid j t) (highBit s j) .second) ≤ 1 / 64 := by
  calc
    _ ≤ jointAverage (fun _ s ↦ bitValue (highBit s j)) := jointAverage_mono (by
      intro t s
      apply ScalarAuction.second_pay_le_value hir
      cases highBit s j <;> norm_num [bitValue, indicator])
    _ = _ := by
      rw [jointAverage_snd, secondAverage_eq]
      cases j <;> norm_num [bitValue, highBit, indicator]

/-- IR and feasibility bound buyer two's grand-bundle payment by its realized total valuation;
under the stated type law this is at most `1/32` in expectation. -/
theorem bundle_second_le (M : BundleAuction) (hir : M.IR firstBundleValue secondBundleValue) :
    jointAverage (fun t s ↦ M.pay (firstBundleBid t) (secondBundleBid s) .second) ≤ 1 / 32 := by
  calc
    _ ≤ jointAverage (fun _ s ↦ secondBundleValue (secondBundleBid s)) := jointAverage_mono (by
      intro t s
      apply ScalarAuction.second_pay_le_value hir
      exact div_nonneg (Nat.cast_nonneg _) (by norm_num))
    _ = _ := by
      rw [jointAverage_snd, secondAverage_eq]
      simp only [secondBundleValue_secondBundleBid]
      norm_num [secondValue, highBit, indicator]

/-- Expected total payments of one of the independently run item auctions. -/
noncomputable def itemAuctionRevenue (j : Item) (M : ItemAuction) : ℝ :=
  jointAverage (fun t s ↦ M.pay (firstItemBid j t) (highBit s j) .first +
    M.pay (firstItemBid j t) (highBit s j) .second)

/-- Sum of the two item auctions' expected revenues. Membership in the separate-sale benchmark
additionally requires each auction to be DSIC and IR. -/
noncomputable def separateAuctionRevenue (M : Item → ItemAuction) : ℝ :=
  itemAuctionRevenue .first (M .first) + itemAuctionRevenue .second (M .second)

/-- Every all-separate benchmark, including randomized auctions, earns at most `97/32`. -/
theorem separate_auction_le (M : Item → ItemAuction)
    (hic : ∀ j, (M j).DSIC itemBidValue bitValue) (hir : ∀ j, (M j).IR itemBidValue bitValue) :
    separateAuctionRevenue M ≤ 97 / 32 := by
  simp only [separateAuctionRevenue, itemAuctionRevenue, jointAverage_add]
  linarith only [item_first_le .first (M .first) (hic .first) (hir .first),
    item_first_le .second (M .second) (hic .second) (hir .second),
    item_second_le .first (M .first) (hir .first), item_second_le .second (M .second) (hir .second)]

/-- Expected revenue when the only scalar object for sale is the indivisible grand bundle. -/
noncomputable def bundleAuctionRevenue (M : BundleAuction) : ℝ :=
  jointAverage (fun t s ↦ M.pay (firstBundleBid t) (secondBundleBid s) .first +
    M.pay (firstBundleBid t) (secondBundleBid s) .second)

/-- Every pure grand-bundle benchmark, including randomized auctions, earns at most `97/32`. -/
theorem bundle_auction_le (M : BundleAuction) (hic : M.DSIC firstBundleValue secondBundleValue)
    (hir : M.IR firstBundleValue secondBundleValue) : bundleAuctionRevenue M ≤ 97 / 32 := by
  simp only [bundleAuctionRevenue, jointAverage_add]
  linarith only [bundle_first_le M hic hir, bundle_second_le M hir]

/-- The zero scalar auction: nobody wins and nobody pays. -/
noncomputable def ScalarAuction.zero (A B : Type) : ScalarAuction A B where
  alloc _ _ _ := 0
  pay _ _ _ := 0
  nonneg _ _ _ := le_rfl
  capacity _ _ := by norm_num

/-- The zero auction is DSIC for any scalar values. -/
theorem ScalarAuction.zero_dsic {A B : Type} (v : A → ℝ) (w : B → ℝ) :
    (ScalarAuction.zero A B).DSIC v w := by
  intro i θ r
  cases i <;> simp [ScalarAuction.zero]

/-- The zero auction is IR for any scalar values. -/
theorem ScalarAuction.zero_ir {A B : Type} (v : A → ℝ) (w : B → ℝ) :
    (ScalarAuction.zero A B).IR v w := by
  intro a b
  simp [ScalarAuction.zero]

/-- The expected revenues of all-separate benchmarks: one DSIC and IR scalar auction per item. -/
def separateRevenueSet : Set ℝ :=
  {r | ∃ M : Item → ItemAuction, (∀ j, (M j).DSIC itemBidValue bitValue) ∧
    (∀ j, (M j).IR itemBidValue bitValue) ∧ separateAuctionRevenue M = r}

/-- The expected revenues of pure grand-bundle benchmarks: one DSIC and IR scalar auction. -/
def bundleRevenueSet : Set ℝ :=
  {r | ∃ M : BundleAuction, M.DSIC firstBundleValue secondBundleValue ∧
    M.IR firstBundleValue secondBundleValue ∧ bundleAuctionRevenue M = r}

/-- `SREV`: the supremum of all-separate benchmark revenue for the two independent buyers. -/
noncomputable def srev : ℝ := sSup separateRevenueSet

/-- `BREV`: the supremum of pure grand-bundle benchmark revenue for the two independent buyers. -/
noncomputable def brev : ℝ := sSup bundleRevenueSet

/-- The zero auctions witness that the separate benchmark class is nonempty. -/
theorem separateRevenueSet_nonempty : separateRevenueSet.Nonempty :=
  ⟨_, fun _ ↦ .zero ItemBid Bool, fun _ ↦ ScalarAuction.zero_dsic _ _,
    fun _ ↦ ScalarAuction.zero_ir _ _, rfl⟩

/-- The zero auction witnesses that the bundle benchmark class is nonempty. -/
theorem bundleRevenueSet_nonempty : bundleRevenueSet.Nonempty :=
  ⟨_, .zero Bool (Fin 3), ScalarAuction.zero_dsic _ _, ScalarAuction.zero_ir _ _, rfl⟩

/-- Every all-separate benchmark revenue is at most `97/32`. -/
theorem separateRevenueSet_le : ∀ r ∈ separateRevenueSet, r ≤ 97 / 32 := by
  rintro r ⟨M, hic, hir, rfl⟩
  exact separate_auction_le M hic hir

/-- Every pure grand-bundle benchmark revenue is at most `97/32`. -/
theorem bundleRevenueSet_le : ∀ r ∈ bundleRevenueSet, r ≤ 97 / 32 := by
  rintro r ⟨M, hic, hir, rfl⟩
  exact bundle_auction_le M hic hir

/-- `SREV ≤ 97/32`. This does not claim that `97/32` is attained. -/
theorem srev_le : srev ≤ 97 / 32 :=
  csSup_le separateRevenueSet_nonempty separateRevenueSet_le

/-- `BREV ≤ 97/32`. This does not claim that `97/32` is attained. -/
theorem brev_le : brev ≤ 97 / 32 :=
  csSup_le bundleRevenueSet_nonempty bundleRevenueSet_le

/-- Each all-separate benchmark earns at most `SREV`. -/
theorem separateAuctionRevenue_le_srev (M : Item → ItemAuction)
    (hic : ∀ j, (M j).DSIC itemBidValue bitValue) (hir : ∀ j, (M j).IR itemBidValue bitValue) :
    separateAuctionRevenue M ≤ srev :=
  le_csSup ⟨97 / 32, separateRevenueSet_le⟩ ⟨M, hic, hir, rfl⟩

/-- Each pure grand-bundle benchmark earns at most `BREV`. -/
theorem bundleAuctionRevenue_le_brev (M : BundleAuction)
    (hic : M.DSIC firstBundleValue secondBundleValue)
    (hir : M.IR firstBundleValue secondBundleValue) : bundleAuctionRevenue M ≤ brev :=
  le_csSup ⟨97 / 32, bundleRevenueSet_le⟩ ⟨M, hic, hir, rfl⟩

/-- The physical mechanism's revenue exceeds the common benchmark bound `97/32` by exactly
`101/1024`. -/
theorem physical_gap : physicalRevenue - 97 / 32 = 101 / 1024 := by
  rw [physical_revenue]
  norm_num

/-- The physical mechanism beats `SREV` by at least `101/1024`. -/
theorem srev_add_le_physical : srev + 101 / 1024 ≤ physicalRevenue := by
  linarith only [srev_le, physical_gap]

/-- The physical mechanism beats `BREV` by at least `101/1024`. -/
theorem brev_add_le_physical : brev + 101 / 1024 ≤ physicalRevenue := by
  linarith only [brev_le, physical_gap]

/-- `SREV` is strictly below the physical mechanism's revenue. -/
theorem srev_lt_physical : srev < physicalRevenue := by
  linarith only [srev_add_le_physical]

/-- `BREV` is strictly below the physical mechanism's revenue. -/
theorem brev_lt_physical : brev < physicalRevenue := by
  linarith only [brev_add_le_physical]

/-- The physical mechanism beats every all-separate benchmark. -/
theorem separate_auction_lt_physical (M : Item → ItemAuction)
    (hic : ∀ j, (M j).DSIC itemBidValue bitValue) (hir : ∀ j, (M j).IR itemBidValue bitValue) :
    separateAuctionRevenue M < physicalRevenue := by
  linarith only [separate_auction_le M hic hir, physical_gap]

/-- The physical mechanism beats every pure bundle benchmark. -/
theorem bundle_auction_lt_physical (M : BundleAuction)
    (hic : M.DSIC firstBundleValue secondBundleValue)
    (hir : M.IR firstBundleValue secondBundleValue) : bundleAuctionRevenue M < physicalRevenue := by
  linarith only [bundle_auction_le M hic hir, physical_gap]

end MathlibExt.GameTheory.MechanismDesign.ThreeTypeRevenue
