/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Combinatorics.Coding.CycleShannonBounds
public import MathlibExt.Combinatorics.Coding.PolakSchrijver
public import MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleElevenConstruction
public import MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleTwentyOneConstruction
public import MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleTwentyOneLowerBound
public import MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleTwentyThreeConstruction
public import MathlibExt.Combinatorics.Coding.CycleShannonBoundsLovasz1979UpperBound
public import MathlibExt.Combinatorics.Coding.CycleShannonBoundsMathewOstergard2017LowerBound
public import MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleNineteenConstruction
public import MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleNineteenLowerBound
public import MathlibExt.Combinatorics.Coding.CycleShannonBoundsIttyRosinCarstensenReichman2026LowerBound
public import MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleSevenLowerBound

/-!
# Itty–Rosin–Carstensen–Reichman code of dimension 10 for the 7-cycle

Each length-ten codeword is the concatenation of two five-letter halves over `ZMod 7`.
The halves come from three explicit families: 359 stem words, 367 base words, and two
groups of 8 port words. The code has a 359-by-359 block pairing stem words with stem
words, plus an 8-by-367 block (port word, base word) and a 367-by-8 block (base word,
port word). The port group is the base word's tag in the first block and the opposite
of its tag in the second. When the base word is close to no port word, the group is a
default `portSide j` that depends only on the port index. Kernel-checked separation
certificates for the five-letter halves show that two confusable codewords share both
halves, hence coincide. Counting the index type gives exactly
`359 * 359 + (8 * 367 + 367 * 8) = 134753` codewords.

## Main results

The main result of this module is the following theorem:

MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted.ittyRosinCarstensenReichman2026Construction

It states that there is an independent code for the 7-cycle with words of length 10 over
`ZMod 7` and exactly 134753 codewords.

## References

* Source: Itty--Rosin--Carstensen--Reichman, arXiv:2607.21517, tenth-power construction.
* Source: Optimization Problems, constant 9a, pinned at
  `2c1968cd520b60f1cf3cf50749f7285e800e4e15`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted

open MathlibExt.Combinatorics.Coding.CycleGraphCode

private abbrev Half := Fin 5 → ZMod 7
/-- The base-seven expansion of `n` gives the five letters, starting with letter zero. -/
private def wordOfDigits (n : ℕ) : Half := fun i ↦ ((n / 7 ^ i.val : ℕ) : ZMod 7)
/-- The 359 stem words, stored as base-seven numbers. -/
private def stemRows : Array ℕ := #[
  700, 5208, 9716, 14567, 4669, 9177, 13692, 1393, 5852, 10360, 15211, 2912,
  7420, 11054, 3557, 8065, 12573, 617, 5132, 11698, 16549, 4250, 8758, 1261,
  5769, 10284, 14792, 2493, 9402, 13910, 1954, 6462, 15730, 3088, 7596, 12104,
  148, 7057, 11565, 16423, 3781, 8240, 12748, 792, 5300, 9808, 14659, 4768,
  8933, 13441, 1485, 5944, 10452, 15303, 3004, 7519, 14085, 2129, 6637, 11145,
  3648, 373, 4881, 11790, 16641, 4342, 8850, 1360, 5525, 10033, 14884, 2585,
  9494, 14002, 2053, 6218, 10677, 15528, 3229, 7737, 12245, 289, 7156, 11321,
  16172, 3873, 8332, 12840, 884, 5392, 9907, 14415, 4517, 9025, 13533, 1577,
  6036, 15402, 2760, 7268, 14177, 2221, 6729, 11237, 3747, 7912, 12420, 464,
  4972, 11881, 16732, 1109, 5617, 10125, 14976, 2677, 9593, 13758, 1802, 6310,
  10769, 15620, 3321, 7829, 12344, 45, 6954, 11462, 16313, 4014, 8473, 983,
  5148, 9656, 14507, 4609, 9117, 13625, 6135, 10300, 15151, 2852, 7360, 14269,
  2313, 6828, 10993, 3496, 8004, 12512, 556, 5064, 11980, 16488, 4189, 8697,
  13156, 1200, 5708, 2433, 9342, 13850, 1894, 6402, 10861, 15712, 3420, 7585,
  12093, 137, 7046, 11554, 16405, 8572, 12737, 781, 5289, 9797, 14648, 4750,
  9216, 13381, 5884, 10392, 15243, 2944, 7452, 14368, 2069, 6577, 11085, 3588,
  8096, 12604, 655, 4820, 11729, 16580, 4281, 8789, 13248, 5807, 9972, 14823,
  2524, 9433, 13941, 1985, 10960, 15468, 3169, 7677, 12185, 229, 7138, 11653,
  16161, 3862, 8321, 12829, 873, 5381, 9889, 14747, 4506, 9014, 13522, 6025,
  10533, 15384, 3043, 7208, 14117, 2161, 6669, 11177, 8195, 12360, 404, 4912,
  11821, 4373, 8888, 13347, 1048, 5556, 10064, 14040, 6012, 10520, 15371, 3079,
  7244, 2197, 6705, 11213, 16064, 8231, 440, 4948, 11857, 16708, 4409, 8875,
  1035, 5543, 10051, 14902, 2603, 9512, 1728, 6236, 10695, 15546, 3247, 7755,
  314, 6880, 11388, 16239, 3940, 8399, 951, 5466, 9631, 14482, 4584, 9092,
  13600, 1644, 15120, 2821, 7329, 2282, 6790, 11305, 3465, 7973, 525, 5033,
  11942, 16800, 4158, 8666, 1169, 5677, 10185, 15036, 2695, 9261, 13769, 1813,
  6321, 10780, 15631, 7847, 56, 6965, 11473, 16324, 4025, 12999, 3332, 12012,
  8491, 6545, 14238, 10612, 2380, 15813, 12824, 10879, 15905, 13266, 10551, 12672,
  4440, 15795, 8606, 12981, 1376, 15887, 1292, 10217, 4106, 3680, 16329, 215,
  9525, 1741, 6249, 859, 5367, 1566, 12263, 12907, 11402, 12095, 12739]
/-- The 367 base words, stored as base-seven numbers. -/
private def baseRows : Array ℕ := #[
  700, 5152, 9604, 16464, 4158, 8610, 13068, 720, 5515, 9967, 14426, 4472,
  8924, 10029, 2476, 9329, 13781, 1433, 5884, 10385, 14844, 2489, 9342, 1789,
  6241, 10692, 15151, 2796, 7297, 14150, 1802, 6254, 15507, 3152, 7604, 12056,
  2109, 6610, 11062, 15520, 3165, 7960, 12412, 64, 6917, 11369, 15828, 3521,
  7973, 12425, 77, 4872, 11725, 16184, 3829, 8287, 12788, 440, 4892, 11745,
  16204, 4192, 796, 5248, 9749, 16609, 4254, 8706, 1152, 5604, 10056, 14515,
  4561, 9062, 13514, 1165, 5617, 10412, 14871, 2516, 9369, 13821, 1473, 5973,
  10425, 14884, 2529, 7324, 14177, 1829, 6281, 10732, 15191, 2885, 7337, 14190,
  1842, 6637, 15547, 3192, 7644, 12145, 2198, 6650, 11102, 3555, 8007, 12459,
  111, 6964, 11465, 15924, 516, 4968, 11821, 16280, 3925, 8425, 12877, 529,
  4981, 9776, 16636, 4281, 8733, 13184, 836, 5337, 9789, 16649, 4294, 9089,
  1192, 5644, 10096, 14555, 4650, 9102, 13554, 6000, 10452, 14911, 2556, 9409,
  13910, 1562, 6013, 10465, 2912, 7364, 14217, 1869, 6321, 10828, 15287, 2932,
  7384, 12179, 2232, 6684, 15643, 3288, 7789, 12241, 2294, 6746, 11541, 16000,
  3644, 8096, 12548, 200, 7102, 11554, 16013, 8452, 12904, 556, 5008, 11861,
  16320, 4014, 8465, 12917, 5364, 9816, 16676, 4321, 8773, 13273, 925, 5377,
  9829, 4677, 9129, 13581, 1232, 5684, 10185, 14644, 4690, 9142, 13937, 6047,
  10499, 14958, 2603, 9505, 13957, 1609, 10904, 15363, 3008, 7460, 14313, 1965,
  6466, 10917, 15376, 3021, 7816, 12268, 2321, 6773, 11225, 15683, 3377, 7829,
  12281, 7129, 11581, 16040, 3684, 8136, 12637, 289, 7142, 11594, 8492, 12944,
  596, 5048, 11950, 4054, 8505, 13300, 952, 5404, 9856, 13320, 10219, 7180,
  11632, 16091, 3735, 8187, 340, 7193, 11645, 16104, 8543, 647, 5099, 12001,
  16460, 4105, 8556, 13364, 1003, 5455, 9907, 16767, 4412, 8913, 1016, 5468,
  10263, 14722, 4768, 9220, 1323, 5824, 10276, 14735, 4781, 9576, 1680, 6138,
  10590, 15049, 2743, 9596, 14048, 1700, 6494, 15111, 2756, 7208, 1762, 6214,
  10665, 3112, 7564, 2069, 6521, 11022, 15480, 3125, 7577, 24, 6877, 11329,
  15788, 3432, 7933, 12385, 37, 6890, 11685, 16144, 8240, 344, 4845, 11698,
  16157, 3802, 13048, 3789, 12692, 8596, 13425, 5528, 14110, 10652, 1076, 15124,
  12023, 11048, 14488, 13794, 11088, 13144, 3568, 15267, 12864, 8069, 13541, 912,
  14631, 1589, 11185, 3658, 4041, 16402, 1960, 8862, 972, 5424, 2323, 6775,
  2334, 13672, 14028, 10281, 2385, 12646, 13002]
@[irreducible] private def stem (i : Fin 359) : Half := wordOfDigits (stemRows.getD i.val 0)
@[irreducible] private def base (i : Fin 367) : Half := wordOfDigits (baseRows.getD i.val 0)
/-- The two groups of 8 port words, stored as base-seven numbers. -/
@[irreducible] private def port (c : Bool) (j : Fin 8) : Half :=
  wordOfDigits ((if c then #[
  16046, 13065, 10708, 15075, 13677, 12277, 15910, 6110] else #[
  15996, 13358, 13158, 14733, 14027, 14329, 1553, 3716]).getD j.val 0)
/-- Two halves are close when their letters agree up to one step in every coordinate. -/
private def Close (a b : Half) : Prop :=
  ∀ i, a i = b i ∨ a i = b i + 1 ∨ b i = a i + 1
private instance (a b : Half) : Decidable (Close a b) :=
  inferInstanceAs (Decidable (∀ i, a i = b i ∨ a i = b i + 1 ∨ b i = a i + 1))
/-- Default port side for untagged base words. -/
private def portSide (j : Fin 8) : Bool := decide (j.val ≠ 0 ∧ j.val ≠ 5 ∧ j.val ≠ 6)
/-- The port group a base word is close to, when there is one. -/
@[irreducible] private def tag (x : Fin 367) : Option Bool :=
  if ∃ j, Close (base x) (port false j) then some false
  else if ∃ j, Close (base x) (port true j) then some true else none
private theorem stem_sep : ∀ i j, Close (stem i) (stem j) → i = j := by decide +kernel
private theorem base_sep : ∀ i j, Close (base i) (base j) → i = j := by decide +kernel
private theorem stem_port : ∀ i c j, ¬ Close (stem i) (port c j) := by decide +kernel
private theorem ports_sep : ∀ f : Option Bool, ∀ i j,
    Close (port (f.getD (portSide i)) i) (port (f.getD (portSide j)) j) → i = j := by
  decide +kernel
private theorem base_tag : ∀ x c j, Close (base x) (port c j) → tag x = some c := by
  decide +kernel
private theorem close_symm (a b : Half) (h : Close a b) : Close b a := by
  intro i
  rcases h i with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
private theorem tag_opposition : ∀ (f g : Option Bool) (a b : Bool),
    f = some ((g.map not).getD a) → g = some (f.getD b) → False := by
  decide
private abbrev Index := (Fin 359 × Fin 359) ⊕ ((Fin 8 × Fin 367) ⊕ (Fin 367 × Fin 8))
private def halves : Index → Half × Half
  | .inl (a, b) => (stem a, stem b)
  | .inr (.inl (j, x)) => (port ((tag x).getD (portSide j)) j, base x)
  | .inr (.inr (x, j)) => (base x, port (((tag x).map not).getD (portSide j)) j)
private theorem halves_sep (s t : Index)
    (h₁ : Close (halves s).1 (halves t).1) (h₂ : Close (halves s).2 (halves t).2) : s = t := by
  rcases s with ⟨a, b⟩ | (⟨i, x⟩ | ⟨x, i⟩) <;>
    rcases t with ⟨c, d⟩ | (⟨j, y⟩ | ⟨y, j⟩) <;> simp only [halves] at h₁ h₂
  · exact congrArg Sum.inl (Prod.ext (stem_sep _ _ h₁) (stem_sep _ _ h₂))
  · exact (stem_port _ _ _ h₁).elim
  · exact (stem_port _ _ _ h₂).elim
  · exact (stem_port _ _ _ (close_symm _ _ h₁)).elim
  · have hxy := base_sep _ _ h₂
    subst y
    have hij := ports_sep (tag x) _ _ h₁
    subst j
    rfl
  · have hx := base_tag _ _ _ h₂
    have hy := base_tag _ _ _ (close_symm _ _ h₁)
    exact (tag_opposition (tag x) (tag y) (portSide j) (portSide i) hx hy).elim
  · exact (stem_port _ _ _ (close_symm _ _ h₂)).elim
  · have hx := base_tag _ _ _ h₁
    have hy := base_tag _ _ _ (close_symm _ _ h₂)
    exact (tag_opposition (tag y) (tag x) (portSide i) (portSide j) hy hx).elim
  · have hxy := base_sep _ _ h₁
    subst y
    have hij := ports_sep ((tag x).map not) _ _ h₂
    subst j
    rfl
@[irreducible] private def code (s : Index) : Fin 10 → ZMod 7 :=
  Fin.append (halves s).1 (halves s).2
private theorem code_injective : Function.Injective code := by
  intro s t h
  apply halves_sep s t
  · intro i
    exact Or.inl (by simpa only [code, Fin.append_left] using congrFun h (Fin.castAdd 5 i))
  · intro i
    exact Or.inl (by simpa only [code, Fin.append_right] using congrFun h (Fin.natAdd 5 i))
@[irreducible] private instance : Fintype Index := inferInstance
@[irreducible] private def indices : Finset Index := Finset.univ
/-- **Itty–Rosin–Carstensen–Reichman code of dimension 10 for the 7-cycle.** There is a finite
set $A$ of words of length $10$ over $\mathbb{Z}/7\mathbb{Z}$ that is an independent code for the
$7$-cycle and has exactly $134753$ elements.

Source: Itty--Rosin--Carstensen--Reichman, arXiv:2607.21517, tenth-power construction. -/
public theorem ittyRosinCarstensenReichman2026Construction :
  ∃ A : Finset (Fin 10 → ZMod 7), IsCycleCode 7 A ∧ A.card = 134753 := by
  classical
  refine ⟨indices.map ⟨code, code_injective⟩, ?_, ?_⟩
  · apply isCycleCode_iff_eq_of_confusable.mpr
    intro a ha b hb hab
    obtain ⟨s, _, hs⟩ := Finset.mem_map.mp ha
    obtain ⟨t, _, ht⟩ := Finset.mem_map.mp hb
    change code s = a at hs
    change code t = b at ht
    rw [← hs, ← ht] at hab ⊢
    have hn : ∀ i, code s i = code t i ∨ code s i = code t i + 1 ∨
        code t i = code s i + 1 := by
      intro i
      rcases hab i with h | h | h
      · right; right
        have h' : code t i - code s i = 1 := by rw [← neg_sub, h]; simp
        simpa only [add_comm] using sub_eq_iff_eq_add.mp h'
      · exact Or.inl (sub_eq_zero.mp h)
      · right; left
        simpa only [add_comm] using sub_eq_iff_eq_add.mp h
    have he : s = t := halves_sep s t
      (fun i ↦ by simpa only [code, Fin.append_left] using hn (Fin.castAdd 5 i))
      (fun i ↦ by simpa only [code, Fin.append_right] using hn (Fin.natAdd 5 i))
    exact congrArg code he
  · rw [Finset.card_map]
    unfold indices
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    simp only [Index, Nat.card_sum, Nat.card_prod, Nat.card_fin]

end MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted
