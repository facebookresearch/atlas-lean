/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.Contracts.Admissions
public import MathlibExt.GameTheory.Matching.Contracts.Incentives

/-! # Truthful reporting by residents in responsive college admissions

Resident-proposing deferred acceptance `residentDA` makes truthful reporting a dominant strategy
for every resident (Dubins and Freedman 1981; Roth 1982, Theorem 5 for marriage; Roth and
Sotomayor 1990, Theorem 5.16 for responsive admissions). We obtain it as the specialization of
Hatfield and Milgrom, *Matching with Contracts*, AER 95 (2005), Theorem 11
(`Market.doctorChoice_doctorOptimal_union`) to the contract market `admissionsMarket` with one
contract per resident and college, whose colleges' responsive choices satisfy substitutes and the
law of aggregate demand.

There is no money. Quotas `q`, college priorities `cp` and every other resident's strict report
stay fixed; resident `s` replaces its strict order by any report, and both outcomes are compared
by the *true* order `sp s`.

* `doctorOptimal_withPref_contractList`, `doctorOptimal_withPref_orderOfList`: a resident's
  report of a strict order, or of an arbitrary list of its own contracts, changes the
  doctor-optimal stable set of the contract market to the graph of `residentDA` at the updated
  profile (the projection through `isStable_graph_iff` and `doctorOptimal_eq_graph_residentDA`).
* `residentDA_truthful`: no strict-order misreport gives `s` a college it truly prefers.
* `residentDA_truthful_list`, `truthful_contract_report`: the same for arbitrary list reports.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.Contracts.Admissions

open Finset MathlibExt.Order MathlibExt.GameTheory.Matching.RuralHospitals
open MathlibExt.GameTheory.Matching.CollegeAdmissions

section Truthful

variable {S C : Type*} [DecidableEq S] [DecidableEq C] [Fintype S] [Fintype C]
  {q : C → ℕ} {sp : MPrefsSingle S C} {cp : WPrefsSingle S C}

/-- Revealed preference between two assignments: if student `s` is individually rational at `v`
and chooses from the contracts of `v` and `w` together as from those of `v`, then `s` does not
strictly prefer its college under `w` to its college under `v`. -/
theorem not_lt_of_doctorChoice_union {v w : S → Option C} {s : S}
    (hv : ¬ (sp s).lt none (v s))
    (h : (admissionsMarket q sp cp).doctorChoice s (graph v ∪ graph w) =
      (admissionsMarket q sp cp).doctorChoice s (graph v)) :
    ¬ (sp s).lt (w s) (v s) := by
  intro hlt
  cases hw : w s with
  | none => rw [hw] at hlt; exact hv hlt
  | some d =>
    rw [hw] at hlt
    have hdmem : (s, d) ∈ graph v ∪ graph w := mem_union_right _ (mem_graph.2 hw)
    cases hvs : v s with
    | none =>
      rw [hvs] at hlt
      have hn : (admissionsMarket q sp cp).doctorChoice s (graph v) = none := by
        refine doctorChoice_admissions_eq_none_iff.2 fun d' hd' => ?_
        have h' : v s = some d' := mem_graph.1 hd'
        rw [hvs] at h'
        exact absurd h' (by simp)
      rw [hn] at h
      exact doctorChoice_admissions_eq_none_iff.1 h d hdmem hlt
    | some c =>
      rw [hvs] at hlt hv
      have hc : (admissionsMarket q sp cp).doctorChoice s (graph v) = some (s, c) := by
        refine doctorChoice_admissions_eq_some_iff.2
          ⟨rfl, mem_graph.2 hvs, lt_of_not_lt' _ (by simp) hv, fun d' hd' => ?_⟩
        have h' : v s = some d' := mem_graph.1 hd'
        rw [Option.some.inj (h'.symm.trans hvs)]
        exact (sp s).irrefl _
      rw [hc] at h
      exact (doctorChoice_admissions_eq_some_iff.1 h).2.2.2 d hdmem hlt

omit [DecidableEq S] [Fintype S] in
/-- The contracts reporting the strict order `o` of student `s`. -/
noncomputable def contractList (s : S) (o : StrictTotalOrder (Option C)) : List (S × C) :=
  (prefList o).map fun c => (s, c)

omit [Fintype S] in
theorem contractList_doctor {s : S} {o : StrictTotalOrder (Option C)} :
    ∀ x ∈ contractList s o, (admissionsMarket q sp cp).doctor x = s := by
  intro x hx
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
  rfl

/-- A contract report of `s` that chooses from every menu as the strict order `o` turns the
contract market into the admissions market of the profile in which only `s` reports `o`. -/
theorem withPref_congr {s : S} {L : List (S × C)}
    {hL : ∀ x ∈ L, (admissionsMarket q sp cp).doctor x = s} {o : StrictTotalOrder (Option C)}
    (hfind : ∀ T : Finset (S × C), (L.find? fun x => decide (x ∈ T)) =
      (contractList s o).find? fun x => decide (x ∈ T)) :
    ((admissionsMarket q sp cp).withPref s L hL).doctorOptimal =
      (admissionsMarket q (Function.update sp s o) cp).doctorOptimal := by
  refine (Market.congr_choices (m := (admissionsMarket q sp cp).withPref s L hL)
    (m' := admissionsMarket q (Function.update sp s o) cp) rfl rfl rfl ?_).2.2.2
  funext d T
  by_cases hd : d = s
  · subst hd
    rw [Market.doctorChoice_withPref_self, hfind, admissionsMarket, doctorChoice_market,
      Function.update_self, contractList, List.find?_map]
    rfl
  · rw [Market.doctorChoice_withPref_of_ne hd, admissionsMarket, admissionsMarket,
      doctorChoice_market, doctorChoice_market, Function.update_of_ne hd]

/-- **Projection of a strict-order report.** If student `s` reports the strict order `o` and
everyone else reports truthfully, the doctor-optimal stable set is the graph of resident DA at the
updated profile. -/
theorem doctorOptimal_withPref_contractList (s : S) (o : StrictTotalOrder (Option C)) :
    ((admissionsMarket q sp cp).withPref s (contractList s o) contractList_doctor).doctorOptimal =
      graph (residentDA q (Function.update sp s o) cp).assign := by
  rw [withPref_congr (fun _ => rfl), doctorOptimal_eq_graph_residentDA]

/-- **Projection of an arbitrary list report.** If student `s` reports any list of its own
contracts, repetitions allowed, the doctor-optimal stable set is the graph of resident DA at the
profile in which `s` reports the strict order the list induces. -/
theorem doctorOptimal_withPref_orderOfList (s : S) (L : List (S × C))
    (hL : ∀ x ∈ L, (admissionsMarket q sp cp).doctor x = s) :
    ((admissionsMarket q sp cp).withPref s L hL).doctorOptimal =
      graph (residentDA q (Function.update sp s (orderOfList (L.map Prod.snd))) cp).assign := by
  rw [withPref_congr (o := orderOfList (L.map Prod.snd)), doctorOptimal_eq_graph_residentDA]
  intro T
  have hL' : ∀ x ∈ L, x.1 = s := hL
  conv_lhs => rw [eq_map_snd hL']
  simp only [contractList, List.find?_map, find?_prefList_orderOfList]

omit [DecidableEq C] [Fintype C] in
/-- **Resident truthfulness for deferred acceptance.** With quotas, college priorities and the
other residents' strict reports fixed, no strict-order report gives resident `s` a college that
`s` truly prefers to its assignment under truthful resident-proposing deferred acceptance. -/
theorem residentDA_truthful [Finite C] (s : S) (o : StrictTotalOrder (Option C)) :
    ¬ (sp s).lt ((residentDA q (Function.update sp s o) cp).assign s)
      ((residentDA q sp cp).assign s) := by
  classical
  have := Fintype.ofFinite C
  have h := Market.doctorChoice_doctorOptimal_union (m := admissionsMarket q sp cp)
    substitutes_admissions lawOfAggregateDemand_admissions s (contractList s o) contractList_doctor
  rw [doctorOptimal_withPref_contractList, doctorOptimal_eq_graph_residentDA] at h
  exact not_lt_of_doctorChoice_union ((residentDA_stable q sp cp).1 s) h

/-- Resident truthfulness against an arbitrary list report of colleges, repetitions allowed,
read as the strict order it induces. -/
theorem residentDA_truthful_list (s : S) (l : List C) :
    ¬ (sp s).lt ((residentDA q (Function.update sp s (orderOfList l)) cp).assign s)
      ((residentDA q sp cp).assign s) :=
  residentDA_truthful s (orderOfList l)

/-- Resident truthfulness in the contract market itself: whatever list of its own contracts
resident `s` reports, no contract `s` obtains is with a college it truly prefers to its truthful
deferred-acceptance assignment. -/
theorem truthful_contract_report (s : S) (L : List (S × C))
    (hL : ∀ x ∈ L, (admissionsMarket q sp cp).doctor x = s) (c : C)
    (hc : (s, c) ∈ ((admissionsMarket q sp cp).withPref s L hL).doctorOptimal) :
    ¬ (sp s).lt (some c) ((residentDA q sp cp).assign s) := by
  rw [doctorOptimal_withPref_orderOfList, mem_graph] at hc
  have := residentDA_truthful_list (q := q) (sp := sp) (cp := cp) s (L.map Prod.snd)
  rwa [hc] at this

end Truthful

end MathlibExt.GameTheory.Matching.Contracts.Admissions
