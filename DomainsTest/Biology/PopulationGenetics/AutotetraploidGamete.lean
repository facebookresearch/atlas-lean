/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.AutotetraploidGamete

/-!
# Tests for parental-origin chains for autotetraploid gametes

Instances of `WantedExt.Biology.AutotetraploidGameteWanted.parentalOrigin_markov`
at two intervals with unit distances: homolog rows, the Markov identity and the
initial law under bivalent and quadrivalent formations, the formation prior, the
zygote product law, parent tagging under selfing and for distinct parents, the
strict increase of both recombination fractions between distances 0 and 1, their
values at distance 0, and `uniformDisagreement 1 = 1/2` and
`uniformDisagreement 3 = 3/4`; the Markov identity at the second interval with
distances varying by interval; plus direct checks of `origins` under each
formation and the initial weights.
-/


namespace DomainsTest.Biology.PopulationGenetics.AutotetraploidGamete

open WantedExt.Biology.AutotetraploidGameteWanted
open MathlibExt.Biology.PopulationGenetics.Linkage

/-- Bivalent homolog rows are nonnegative with total mass one at distance one. -/
theorem bivalent_row_unit_distance (a : HomologState .bi12_34) :
    (∀ b, 0 ≤ homologTransition .bi12_34 1 a b) ∧
      ∑ b, homologTransition .bi12_34 1 a b = 1 := by
  have h := (parentalOrigin_markov.{0} 2 (fun _ => 1) (fun _ => zero_le_one)).1 0 .bi12_34 a
  exact h

/-- Quadrivalent homolog rows are nonnegative with total mass one at distance one. -/
theorem quadrivalent_row_unit_distance (a : HomologState .quadrivalent) :
    (∀ b, 0 ≤ homologTransition .quadrivalent 1 a b) ∧
      ∑ b, homologTransition .quadrivalent 1 a b = 1 := by
  have h := (parentalOrigin_markov.{0} 2 (fun _ => 1) (fun _ => zero_le_one)).1 0 .quadrivalent a
  exact h

/-- The Markov identity at the first interval of a bivalent meiosis. -/
theorem markov_first_interval_bivalent (h : Fin 1 → GameteState .bi12_34)
    (b : GameteState .bi12_34) :
    ∃ q : PMF (GametePath 2 .bi12_34),
      eventProb q (fun x => HasHistory 2 .bi12_34 0 h x ∧ x (0 : Fin 2).succ = b) =
        eventProb q (HasHistory 2 .bi12_34 0 h) *
          gameteTransition .bi12_34 1 (h (Fin.last 0)) b := by
  obtain ⟨-, ⟨q, -, -, -, hB4, -, -⟩, -, -, -, -, -, -, -, -⟩ :=
    parentalOrigin_markov.{0} 2 (fun _ => 1) (fun _ => zero_le_one)
  exact ⟨q .bi12_34, hB4 .bi12_34 0 h b⟩

/-- The Markov identity at the first interval of a quadrivalent meiosis. -/
theorem markov_first_interval_quadrivalent (h : Fin 1 → GameteState .quadrivalent)
    (b : GameteState .quadrivalent) :
    ∃ q : PMF (GametePath 2 .quadrivalent),
      eventProb q (fun x => HasHistory 2 .quadrivalent 0 h x ∧ x (0 : Fin 2).succ = b) =
        eventProb q (HasHistory 2 .quadrivalent 0 h) *
          gameteTransition .quadrivalent 1 (h (Fin.last 0)) b := by
  obtain ⟨-, ⟨q, -, -, -, hB4, -, -⟩, -, -, -, -, -, -, -, -⟩ :=
    parentalOrigin_markov.{0} 2 (fun _ => 1) (fun _ => zero_le_one)
  exact ⟨q .quadrivalent, hB4 .quadrivalent 0 h b⟩

/-- The Markov identity at the second interval with distances varying by interval. -/
theorem markov_second_interval_varying_distances
    (h : Fin ((1 : Fin 2).val + 1) → GameteState .bi12_34)
    (b : GameteState .bi12_34) :
    ∃ q : PMF (GametePath 2 .bi12_34),
      eventProb q (fun x => HasHistory 2 .bi12_34 1 h x ∧ x (1 : Fin 2).succ = b) =
        eventProb q (HasHistory 2 .bi12_34 1 h) *
          gameteTransition .bi12_34 (![1, 2] 1) (h (Fin.last (1 : Fin 2).val)) b := by
  have hd : ∀ t : Fin 2, 0 ≤ (![1, 2] : Fin 2 → ℝ) t := by
    rw [Fin.forall_fin_two]
    constructor <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_fin_one]
  obtain ⟨-, ⟨q, -, -, -, hB4, -, -⟩, -, -, -, -, -, -, -, -⟩ :=
    parentalOrigin_markov.{0} 2 ![1, 2] hd
  exact ⟨q .bi12_34, hB4 .bi12_34 1 h b⟩

/-- The initial law of a bivalent meiosis is the initial weight. -/
theorem initial_law_bivalent (s : GameteState .bi12_34) :
    ∃ q : PMF (GametePath 2 .bi12_34),
      eventProb q (fun x => x 0 = s) = initialWeight .bi12_34 s := by
  obtain ⟨-, ⟨q, -, -, hB3, -, -, -⟩, -, -, -, -, -, -, -, -⟩ :=
    parentalOrigin_markov.{0} 2 (fun _ => 1) (fun _ => zero_le_one)
  exact ⟨q .bi12_34, hB3 .bi12_34 s⟩

/-- The initial law of a quadrivalent meiosis is the initial weight. -/
theorem initial_law_quadrivalent (s : GameteState .quadrivalent) :
    ∃ q : PMF (GametePath 2 .quadrivalent),
      eventProb q (fun x => x 0 = s) = initialWeight .quadrivalent s := by
  obtain ⟨-, ⟨q, -, -, hB3, -, -, -⟩, -, -, -, -, -, -, -, -⟩ :=
    parentalOrigin_markov.{0} 2 (fun _ => 1) (fun _ => zero_le_one)
  exact ⟨q .quadrivalent, hB3 .quadrivalent s⟩

/-- The formation prior is uniform on the three bivalents and the quadrivalent. -/
theorem formation_prior (v : Formation) :
    ∃ p : PMF (Meiosis 2), eventProb p (fun m => m.1 = v) = 1 / 4 := by
  obtain ⟨-, ⟨-, -, -, -, -, -, p, -, hC2, -, -⟩, -, -, -, -, -, -, -, -⟩ :=
    parentalOrigin_markov.{0} 2 (fun _ => 1) (fun _ => zero_le_one)
  exact ⟨p, hC2 v⟩

/-- The zygote law factors over a bivalent and a quadrivalent gamete. -/
theorem zygote_product_mixed (x : GametePath 2 .bi12_34)
    (y : GametePath 2 .quadrivalent) :
    ∃ qv : PMF (GametePath 2 .bi12_34), ∃ qw : PMF (GametePath 2 .quadrivalent),
      (independentGametes qv qw (x, y)).toReal =
        initialWeight .bi12_34 (x 0) * initialWeight .quadrivalent (y 0) *
          ∏ t : Fin 2, zygoteTransition .bi12_34 .quadrivalent 1
            (x t.castSucc, y t.castSucc) (x t.succ, y t.succ) := by
  obtain ⟨-, ⟨q, -, -, -, -, hB5, -⟩, -, -, -, -, -, -, -, -⟩ :=
    parentalOrigin_markov.{0} 2 (fun _ => 1) (fun _ => zero_le_one)
  exact ⟨q .bi12_34, q .quadrivalent, hB5 .bi12_34 .quadrivalent x y⟩

/-- Parent tagging commutes with independent gametes under selfing. -/
theorem parent_tagging_selfing :
    ∃ p : PMF (Meiosis 2),
      (independentGametes p p).map
          (fun m => (parentalPath 2 () m.1, parentalPath 2 () m.2)) =
        independentGametes (p.map (parentalPath 2 ()))
          (p.map (parentalPath 2 ())) := by
  obtain ⟨-, ⟨-, -, -, -, -, -, p, -, -, -, hC4⟩, -, -, -, -, -, -, -, -⟩ :=
    parentalOrigin_markov.{0} 2 (fun _ => 1) (fun _ => zero_le_one)
  exact ⟨p, hC4 Unit () ()⟩

/-- Parent tagging commutes with independent gametes for distinct parents. -/
theorem parent_tagging_distinct_parents :
    ∃ p : PMF (Meiosis 2),
      (independentGametes p p).map
          (fun m => (parentalPath 2 true m.1, parentalPath 2 false m.2)) =
        independentGametes (p.map (parentalPath 2 true))
          (p.map (parentalPath 2 false)) := by
  obtain ⟨-, ⟨-, -, -, -, -, -, p, -, -, -, hC4⟩, -, -, -, -, -, -, -, -⟩ :=
    parentalOrigin_markov.{0} 2 (fun _ => 1) (fun _ => zero_le_one)
  exact ⟨p, hC4 Bool true false⟩

/-- Both recombination fractions increase between distances zero and one. -/
theorem recombination_increases_at_one :
    haldane 0 < haldane 1 ∧ quadrivalentRecombination 0 < quadrivalentRecombination 1 := by
  obtain ⟨-, -, hD1, hD2, -, -, -, -, -, -⟩ :=
    parentalOrigin_markov.{0} 2 (fun _ => 1) (fun _ => zero_le_one)
  constructor
  · exact hD1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_lt_one
  · exact hD2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_lt_one

/-- Both recombination fractions vanish at zero, with the disagreement limits. -/
theorem recombination_zero_and_disagreement :
    (haldane 0 = 0 ∧ quadrivalentRecombination 0 = 0) ∧
      (uniformDisagreement 1 = 1 / 2 ∧ uniformDisagreement 3 = 3 / 4) := by
  obtain ⟨-, -, -, -, hE1, hE2, -, -, hG1, hG2⟩ :=
    parentalOrigin_markov.{0} 2 (fun _ => 1) (fun _ => zero_le_one)
  exact ⟨⟨hE1, hE2⟩, ⟨hG1, hG2⟩⟩

/-- Origins under `[1:2][3:4]` come from `{1,2}` and `{3,4}`. -/
theorem origins_bi12_34 :
    origins .bi12_34 ((⟨0, by decide⟩ : Fin 2), (⟨0, by decide⟩ : Fin 2)) = (0, 2) :=
  rfl

/-- Origins under `[1:3][2:4]` come from `{1,3}` and `{2,4}`. -/
theorem origins_bi13_24 :
    origins .bi13_24 ((⟨1, by decide⟩ : Fin 2), (⟨1, by decide⟩ : Fin 2)) = (2, 3) :=
  rfl

/-- Origins under `[1:4][2:3]` come from `{1,4}` and `{2,3}`. -/
theorem origins_bi14_23 :
    origins .bi14_23 ((⟨1, by decide⟩ : Fin 2), (⟨1, by decide⟩ : Fin 2)) = (3, 2) :=
  rfl

/-- Quadrivalent origins are the state itself. -/
theorem origins_quadrivalent :
    origins .quadrivalent ((⟨1, by decide⟩ : Fin 4), (⟨2, by decide⟩ : Fin 4)) = (1, 2) :=
  rfl

/-- The initial weight is `1/4` at each bivalent state. -/
theorem initialWeight_bi12_34 (s : GameteState .bi12_34) :
    initialWeight .bi12_34 s = 1 / 4 := by
  unfold initialWeight
  rw [ite_eq_right (by decide : ¬(Formation.bi12_34 = Formation.quadrivalent))]

/-- The initial weight is `1/16` at each quadrivalent state. -/
theorem initialWeight_quadrivalent (s : GameteState .quadrivalent) :
    initialWeight .quadrivalent s = 1 / 16 := by
  unfold initialWeight
  rw [ite_eq_left rfl]

end DomainsTest.Biology.PopulationGenetics.AutotetraploidGamete
