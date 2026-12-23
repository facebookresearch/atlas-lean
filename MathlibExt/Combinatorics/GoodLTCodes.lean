/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Good Locally Testable Codes

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Combinatorics.GoodLTCodes` —
annals_good_lt_codes (manifest `manifests/problems/annals_good_lt_codes.toml`, rev 1, submitter
Thomas Browning, Katerina Hristova, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.Combinatorics.GoodLTCodesWanted` namespace.
Mathematical
statements are unchanged. Source: I. Dinur, S. Evra, R. Livne, A. Lubotzky, and S. Mozes, `Good Locally Testable Codes`, Annals of Math, 203 (2) 2026. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2026-203-2-GoodLTCodes.lean.
Later changes in this repository: the file moved from
`WantedExt/Combinatorics/GoodLTCodesWanted.lean` to `MathlibExt/Combinatorics/GoodLTCodes.lean`, the
`theorem_wanted` became a proved `theorem` (dropping the `Batteries.Util.ProofWanted` import), and
the module docstring was rewritten.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Probability.ProbabilityMassFunction.Constructions
import MathlibExt.Combinatorics.Coding.GoodLTC.BaseCodes
import MathlibExt.Combinatorics.Coding.GoodLTC.Expanders
import MathlibExt.Combinatorics.Coding.GoodLTC.RateDistance
import MathlibExt.Combinatorics.Coding.GoodLTC.Testability

@[expose] public section

namespace MathlibExt.Combinatorics.GoodLTCodesWanted
/-!
# Main theorem of Good Locally Testable Codes

We formalise and prove the main result from I. Dinur, S. Evra, R. Livne,
A. Lubotzky, and S. Mozes, `Good Locally Testable Codes`, Annals of Math, 203 (2) 2026.

The proof combines the four parts of their construction, proved in
`MathlibExt/Combinatorics/Coding/GoodLTC/`: Cayley expander families
(`MathlibExt.Combinatorics.GoodLTC.exists_symmGen_isExpander`), good base codes
(`MathlibExt.Combinatorics.GoodLTC.exists_good_base_codes`), the rate and distance of the
left-right Cayley expander code (`MathlibExt.Combinatorics.GoodLTC.squareCode_rate_distance`)
and its local testability (`MathlibExt.Combinatorics.GoodLTC.squareCode_testable`). The codes
are left-right Cayley expander codes with their coordinates indexed by an enumeration of the
squares, and the tester reads the local view at a uniformly random vertex.
-/

set_option autoImplicit false

namespace GoodLTC

open NNReal

variable (n : ℕ)

local notation "𝔽₂ⁿ" => Fin n → ZMod 2

/-- **Binary code.** A binary code of length $n$ is a linear subspace of $\mathbb{F}_2^n$,
the vector space of words of length $n$ over the two-element field $\mathbb{F}_2$. -/
abbrev BinaryCode : Type := Submodule (ZMod 2) 𝔽₂ⁿ

variable {n} (C : BinaryCode n)

/-- **Dimension of a binary code.** The dimension of a binary code
$C \subseteq \mathbb{F}_2^n$ is its dimension as a vector space over $\mathbb{F}_2$. -/
noncomputable def dim : ℕ := Module.finrank (ZMod 2) C

/-- **Rate of a binary code.** The rate of a binary code $C \subseteq \mathbb{F}_2^n$ is its
dimension over $\mathbb{F}_2$ divided by its length $n$, as a real number; it is $0$ when
$n = 0$. -/
noncomputable def rate : ℝ := dim C / n

/-- **Minimum distance of a binary code.** The distance of a binary code
$C \subseteq \mathbb{F}_2^n$ is the smallest Hamming weight (number of nonzero coordinates) of
a nonzero codeword of $C$, and is $0$ if $C = \{0\}$.

When $C \neq \{0\}$, since $C$ is linear, this is the minimum Hamming distance between two
distinct codewords. -/
noncomputable def distance : ℕ :=
  sInf {d | ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = d}

/-- **Normalised distance of a binary code.** The normalised distance of a binary code
$C \subseteq \mathbb{F}_2^n$ is its distance divided by its length $n$, as a real number; it is
$0$ when $n = 0$. -/
noncomputable def normalisedDistance : ℝ := distance C / n

/-- **Distance from a word to a binary code.** For a binary code $C \subseteq \mathbb{F}_2^n$
and a word $f \in \mathbb{F}_2^n$, the distance from $f$ to $C$ is the minimum, over all
codewords $c \in C$, of the Hamming distance between $f$ and $c$, that is, the number of
coordinates in which $f$ and $c$ differ. -/
noncomputable def distanceFrom (f : 𝔽₂ⁿ) : ℕ :=
  sInf {d | ∃ c ∈ C, hammingNorm (f - c) = d}

/-- **Normalised distance from a word to a binary code.** For a binary code
$C \subseteq \mathbb{F}_2^n$ and a word $f \in \mathbb{F}_2^n$, the normalised distance from $f$
to $C$ is the distance from $f$ to $C$ (the Hamming distance from $f$ to a closest codeword)
divided by the length $n$, as a nonnegative real number; it is $0$ when $n = 0$. -/
noncomputable def normalisedDistanceFrom (f : 𝔽₂ⁿ) : ℝ≥0 := ⟨distanceFrom C f / n, by positivity⟩

/-- **Good family of codes.** Let $(n_i)_{i \in \mathbb{N}}$ be natural numbers and, for each $i$,
let $C_i \subseteq \mathbb{F}_2^{n_i}$ be a binary code of length $n_i$. The family $(C_i)$ is
good if $n_i \to \infty$ as $i \to \infty$ and there is a real number $\varepsilon > 0$ such
that for every $i$ both the rate and the normalised distance of $C_i$ are at least
$\varepsilon$. -/
def IsGood {n : ℕ → ℕ} (𝒞 : (i : ℕ) → BinaryCode (n i)) : Prop :=
  Filter.Tendsto n Filter.atTop Filter.atTop ∧
    ∃ ε > 0, ∀ i, ε ≤ rate (𝒞 i) ∧ ε ≤ normalisedDistance (𝒞 i)

variable (n) in
/-- **Subsets with at most $q$ elements.** For natural numbers $n$ and $q$, this is the
collection of all subsets $S \subseteq \{0, 1, \dots, n - 1\}$ with at most $q$ elements. -/
abbrev cardLE (q : ℕ) : Type :=
  {S : Set (Fin n) // S.ncard ≤ q}

/-- **Locally testable code.** Let $C \subseteq \mathbb{F}_2^n$ be a binary code, let $q$ be a
natural number and let $\kappa \ge 0$ be a real number. A $\kappa$-local tester for $C$ with
$q$ queries consists of a probability distribution on the subsets
$S \subseteq \{0, 1, \dots, n - 1\}$ with at most $q$ elements, together with, for each such
$S$, a set $V_S \subseteq \mathbb{F}_2^S$ of allowed local views, such that:
* if $f \in C$, then $f|_S \in V_S$ for every such $S$;
* for every $f \in \mathbb{F}_2^n$, the probability that $f|_S \notin V_S$ for a random $S$ is
  at least $\kappa$ times the normalised distance from $f$ to $C$.

The code $C$ is $\kappa$-locally testable with $q$ queries exactly when such a tester exists.

Source: Definition 2.3 in `Locally Testable Codes with constant rate, distance, and locality` by
I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes. This probability distribution formulation
is also mentioned immediately after Definition 1.1 in the original paper `Good Locally Testable
Codes`. -/
structure LTC (q : ℕ) (κ : ℝ≥0) (C : BinaryCode n) where
  /-- The probability distribution on the collection of `q`-element (or less) subsets of `Fin n`. -/
  prob : PMF (cardLE n q)
  /-- The set `V_S ⊆ 𝔽₂^S` of allowed local views associated to a given subset `S ⊆ Fin n`. -/
  views (S : cardLE n q) : Set (S.val → ZMod 2)
  cond1 (f : 𝔽₂ⁿ) (hf : f ∈ C) (S : cardLE n q) : Set.domRestrict S f ∈ views S
  cond2 (f : 𝔽₂ⁿ) :
    prob.toMeasure {S | Set.domRestrict S f ∉ views S} ≥ κ * normalisedDistanceFrom C f

open Classical ENNReal in
/-- If a family of `q`-sets of coordinates indexed by a nonempty finite type `G` of checks
satisfies: for every word `f`, `κ` times the normalised distance from `f` to `C` times `|G|` is
at most the number of checks `g` such that `f` agrees with no codeword of `C` on `V g`, then `C`
is `κ`-locally testable with `q` queries. -/
private theorem nonempty_ltc_of_views {q : ℕ} {κ : ℝ≥0} {G : Type*} [Fintype G] [Nonempty G]
    (V : G → Finset (Fin n)) (hV : ∀ g, (V g).card ≤ q)
    (h : ∀ f : Fin n → ZMod 2, (κ : ℝ) * normalisedDistanceFrom C f * Fintype.card G ≤
      (Finset.univ.filter fun g => ∀ c ∈ C, ∃ k ∈ V g, f k ≠ c k).card) :
    Nonempty (LTC q κ C) := by
  let φ : G → cardLE n q := fun g => ⟨↑(V g), by rw [Set.ncard_coe_finset]; exact hV g⟩
  let p : PMF G := PMF.ofFintype (fun _ => (Fintype.card G : ℝ≥0∞)⁻¹)
    (by simp [ENNReal.mul_inv_cancel])
  refine ⟨⟨p.map φ, fun S => {w | ∃ c ∈ C, S.1.domRestrict c = w},
    fun f hf S => ⟨f, hf, rfl⟩, fun f => ?_⟩⟩
  set A := {S : cardLE n q | S.1.domRestrict f ∉ {w | ∃ c ∈ C, S.1.domRestrict c = w}}
  refine le_trans ?_ ((p.map φ).toOuterMeasure_apply_le_toMeasure_apply A)
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype]
  set P : G → Prop := fun g => ∀ c ∈ C, ∃ k ∈ V g, f k ≠ c k
  have hsub : ∀ g, P g → φ g ∈ A := by
    rintro g hg ⟨c, hc, hfc⟩
    obtain ⟨k, hk, hne⟩ := hg c hc
    exact hne (congrFun hfc ⟨k, hk⟩).symm
  have hN : (Fintype.card G : ℝ≥0∞) ≠ 0 := by simp
  have key : (κ * normalisedDistanceFrom C f * Fintype.card G : ℝ≥0) ≤
      (Finset.univ.filter P).card := by
    exact_mod_cast h f
  calc (κ : ℝ≥0∞) * (normalisedDistanceFrom C f : ℝ≥0∞)
      ≤ (Finset.univ.filter P).card / Fintype.card G := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hN) (Or.inl (by simp))]
        exact_mod_cast key
    _ = ∑ g ∈ Finset.univ.filter P, (Fintype.card G : ℝ≥0∞)⁻¹ := by
        simp [div_eq_mul_inv]
    _ ≤ ∑ g, (φ ⁻¹' A).indicator p g := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun g _ => ?_
        split_ifs with hg
        · rw [Set.indicator_of_mem (show g ∈ φ ⁻¹' A from hsub g hg)]
          simp [p]
        · exact zero_le

/-- Reindexing coordinates along an equivalence preserves the Hamming weight. -/
private theorem hammingNorm_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (x : β → ZMod 2) : hammingNorm (x ∘ e) = hammingNorm x :=
  Finset.card_equiv e (by simp)

/-- The binary code of length `n` obtained from a code `D` of functions on a type `α` by
reindexing coordinates along `e : α ≃ Fin n`: it consists of the words `f` with `f ∘ e ∈ D`. -/
private noncomputable def reindex {α : Type*} (e : α ≃ Fin n)
    (D : Submodule (ZMod 2) (α → ZMod 2)) :
    BinaryCode n :=
  D.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap

section reindex

variable {α : Type*} (e : α ≃ Fin n) (D : Submodule (ZMod 2) (α → ZMod 2))

private theorem mem_reindex {f : Fin n → ZMod 2} : f ∈ reindex e D ↔ f ∘ e ∈ D := by
  simp [reindex, Submodule.mem_map_equiv, LinearEquiv.funCongrLeft_symm]
  rfl

private theorem dim_reindex : dim (reindex e D) = Module.finrank (ZMod 2) D :=
  LinearEquiv.finrank_map_eq _ _

private theorem distanceFrom_reindex_le [Fintype α] (f : Fin n → ZMod 2) :
    distanceFrom (reindex e D) f ≤ sInf {d | ∃ c ∈ D, hammingNorm (f ∘ e - c) = d} := by
  obtain ⟨c, hc, hcd⟩ := Nat.sInf_mem (s := {d | ∃ c ∈ D, hammingNorm (f ∘ e - c) = d})
    ⟨_, 0, D.zero_mem, rfl⟩
  refine Nat.sInf_le ⟨c ∘ e.symm, (mem_reindex e D).2 (by simpa [Function.comp_def] using hc), ?_⟩
  rw [← hcd, ← hammingNorm_comp_equiv e]
  congr 1
  ext a
  simp

private theorem le_distance_reindex [Fintype α] {δ : ℝ}
    (hD : ∀ c ∈ D, c ≠ 0 → δ ≤ hammingNorm c) (hne : 0 < dim (reindex e D)) :
    δ ≤ distance (reindex e D) := by
  obtain ⟨⟨c, hc⟩, hc0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hne
  obtain ⟨c', hc', hc'0, hc'd⟩ := Nat.sInf_mem (s := {d | ∃ c ∈ reindex e D, c ≠ 0 ∧
    hammingNorm c = d}) ⟨_, c, hc, by simpa using hc0, rfl⟩
  rw [distance, ← hc'd, ← hammingNorm_comp_equiv e]
  refine hD _ ((mem_reindex e D).1 hc') fun h0 => hc'0 ?_
  ext k
  simpa using congrFun h0 (e.symm k)

end reindex

/--
**Good locally testable codes of every rate below one.** For every real number $\rho$ with
$0 \le \rho < 1$ there exist a natural number $q$, a real number $\kappa > 0$, lengths
$n_i \in \mathbb{N}$ and binary codes $C_i$ of length $n_i$ for $i \in \mathbb{N}$ such that the
family $(C_i)_{i \in \mathbb{N}}$ is good and, for every $i$, the code $C_i$ is $\kappa$-locally
testable with $q$ queries and has rate at least $\rho$.

The source's theorem also asserts that the codes are explicit; explicitness is not formalized.

Source: I. Dinur, S. Evra, R. Livne, A. Lubotzky, and S. Mozes, `Good Locally Testable Codes`, Annals of Math, 203 (2) 2026. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2026-203-2-GoodLTCodes.lean Via leanprover/lean-eval@38361be, problem `annals_good_lt_codes`.
-/
theorem theorem_1_2 (ρ : ℝ≥0) (hρ : ρ < 1) :
    ∃ q, ∃ κ ≠ 0, ∃ (n : ℕ → ℕ), ∃ (𝒞 : (i : ℕ) → BinaryCode (n i)), IsGood 𝒞 ∧
      ∀ i, Nonempty (LTC q κ (𝒞 i)) ∧ rate (𝒞 i) ≥ ρ := by
  have hρ' : (ρ : ℝ) < 1 := by exact_mod_cast hρ
  set ε : ℝ := min ((1 - ρ) / 4) (1 / 8)
  have hε0 : 0 < ε := lt_min (div_pos (by linarith) (by norm_num)) (by norm_num)
  have hερ : (ρ : ℝ) ≤ 1 - 4 * ε := by
    have := min_le_left ((1 - ρ : ℝ) / 4) (1 / 8); linarith
  have hεh : (1 / 2 : ℝ) ≤ 1 - 4 * ε := by
    have := min_le_right ((1 - ρ : ℝ) / 4) (1 / 8); linarith
  obtain ⟨δ₁, σ₁, hδ₁, hσ₁, hcodes⟩ :=
    MathlibExt.Combinatorics.GoodLTC.exists_good_base_codes ε hε0
  obtain ⟨lam₀, hlam₀, htest⟩ := MathlibExt.Combinatorics.GoodLTC.squareCode_testable σ₁ hσ₁
  set lam := min lam₀ (δ₁ / 2)
  have hlam : 0 < lam := lt_min hlam₀ (by linarith)
  have hlamδ : lam < δ₁ := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨δ₂, hδ₂, hrd⟩ :=
    MathlibExt.Combinatorics.GoodLTC.squareCode_rate_distance δ₁ lam hlam.le hlamδ
  obtain ⟨R₀, hR₀⟩ := MathlibExt.Combinatorics.GoodLTC.exists_symmGen_isExpander lam hlam
  obtain ⟨r, hr, hreven, C, hCdim, hCdist, hCtest⟩ := hcodes (max R₀ 1)
  obtain ⟨κ, hκ, hκtest⟩ := htest r
  have hr2 : (2 : ℝ) ≤ r := by
    obtain ⟨k, rfl⟩ := hreven
    have := le_of_max_le_right hr
    exact_mod_cast (show 2 ≤ k + k by omega)
  set ε' : ℝ := min (1 / 2) δ₂
  have key : ∀ i : ℕ, ∃ m : ℕ, ∃ D : BinaryCode m, i ≤ m ∧ ε' ≤ rate D ∧
      ε' ≤ normalisedDistance D ∧ Nonempty (LTC (r * r) ⟨κ, hκ.le⟩ D) ∧ (ρ : ℝ) ≤ rate D := by
    intro i
    obtain ⟨G, _, _, hGcard, S, hS⟩ := hR₀ r (le_of_max_le_left hr) hreven i
    obtain ⟨hcard, hdistSq, hdimSq⟩ := hrd G r S hS C hCdist
    have hloc := hκtest G S (hS.mono hlam.le (min_le_left _ _)) C hCtest
    set e := Fintype.equivFin S.Square
    set m := Fintype.card S.Square
    have hG1 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
    have hGm : (Fintype.card G : ℝ) ≤ m := by
      have h4 : (Fintype.card G : ℝ) * 4 ≤ Fintype.card G * r ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      linarith
    have hm0 : (0 : ℝ) < m := by linarith
    have hrate : 1 - 4 * ε ≤ rate (reindex e (S.squareCode C)) := by
      rw [rate, dim_reindex, le_div_iff₀ hm0]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hm0.le) hdimSq
      have : 4 * (1 - ε) ≤ 4 * (Module.finrank (ZMod 2) C : ℝ) / r := by
        rw [le_div_iff₀ (by linarith)]; linarith
      linarith
    refine ⟨m, reindex e (S.squareCode C), ?_, (min_le_left _ _).trans (hεh.trans hrate),
      ?_, ?_, hερ.trans hrate⟩
    · exact_mod_cast (show (i : ℝ) ≤ m from (by exact_mod_cast hGcard : (i : ℝ) ≤ _).trans hGm)
    · rw [normalisedDistance, le_div_iff₀ hm0]
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hm0.le).trans ?_
      refine le_distance_reindex e _ hdistSq ?_
      have h2 := hεh.trans hrate
      rw [rate] at h2
      have h3 : (0 : ℝ) < dim (reindex e (S.squareCode C)) :=
        (div_pos_iff_of_pos_right hm0).1 (by linarith)
      exact_mod_cast h3
    · classical
      refine nonempty_ltc_of_views _ (G := G)
        (fun g => Finset.univ.image fun p : Fin r × Fin r => e (S.mkSquare g p.1 p.2))
        (fun g => Finset.card_image_le.trans (by simp)) fun f => ?_
      have hd : (distanceFrom (reindex e (S.squareCode C)) f : ℝ) ≤
          S.distToCode (S.squareCode C) (f ∘ e) := by
        exact_mod_cast distanceFrom_reindex_le e _ f
      have hrej : S.rejectCount C (f ∘ e) ≤ (Finset.univ.filter fun g =>
          ∀ c ∈ reindex e (S.squareCode C), ∃ k ∈ Finset.univ.image
            (fun p : Fin r × Fin r => e (S.mkSquare g p.1 p.2)), f k ≠ c k).card := by
        refine Finset.card_le_card fun g => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hg c hc
        by_contra hall
        push Not at hall
        apply hg
        have : S.localView (f ∘ e) g = S.localView (c ∘ e) g := funext₂ fun i j =>
          hall _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))
        rw [this]
        exact (mem_reindex e _).1 hc g
      have hN : (0 : ℝ) < Fintype.card G := by linarith
      change κ * ((distanceFrom (reindex e (S.squareCode C)) f : ℝ) / m) * Fintype.card G ≤ _
      calc κ * ((distanceFrom (reindex e (S.squareCode C)) f : ℝ) / m) * Fintype.card G
          ≤ κ * ((S.distToCode (S.squareCode C) (f ∘ e) : ℝ) / m) * Fintype.card G := by
            gcongr
        _ ≤ (S.rejectCount C (f ∘ e) : ℝ) / Fintype.card G * Fintype.card G :=
            mul_le_mul_of_nonneg_right (hloc (f ∘ e)) hN.le
        _ = S.rejectCount C (f ∘ e) := div_mul_cancel₀ _ hN.ne'
        _ ≤ _ := by exact_mod_cast hrej
  choose n 𝒞 hn hrate hdist hltc hρrate using key
  refine ⟨r * r, ⟨κ, hκ.le⟩, fun h => hκ.ne' (congrArg NNReal.toReal h), n, 𝒞,
    ⟨Filter.tendsto_atTop_mono hn Filter.tendsto_id, ε', lt_min (by norm_num) hδ₂,
      fun i => ⟨hrate i, hdist i⟩⟩, fun i => ⟨hltc i, hρrate i⟩⟩

end GoodLTC

end MathlibExt.Combinatorics.GoodLTCodesWanted
