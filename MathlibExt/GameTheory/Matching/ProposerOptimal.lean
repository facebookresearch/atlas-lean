/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.StableMarriageWithSingles

/-! # The proposer-optimal stable matching with singles

`MathlibExt.GameTheory.Matching.StableMarriageWithSingles` defines cumulative proposals
(`proposalStep`, its least fixed point `proposals`, and `rejects`) and derives the existence of
an individually rational unblocked matching from them. This file defines the proposal matching
those proposals determine and proves that it is the men-optimal stable matching: no stable
matching gives a man a partner he prefers. By the opposition of interests on stable matchings
it is also the women-pessimal one.

This is the strict-preference marriage case of Gale and Shapley, *Amer. Math. Monthly* 69
(1962), §5, Theorem 2, as reported in A. E. Roth, *Deferred acceptance algorithms: history,
theory, practice, and open questions*, International Journal of Game Theory 36 (2008), §1,
Theorem 2 (author manuscript p. 4), in the model of §1 (pp. 2–3): sides of any finite
sizes, unacceptable partners, and remaining single allowed on both sides. Receiver
pessimality is the endpoints corollary of the lattice theorem of Conway, as reported in
D. E. Knuth, *Mariages stables* (1976) and in Roth's §2.1, Theorem 3 (p. 5), read with the
sides exchanged. The proposal matching is modeled by the fixed point of
cumulative proposals; that it is the output of the step-by-step deferred acceptance
procedure is not proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.RuralHospitals

open MathlibExt.Order

variable {M W : Type*}

private theorem mem_proposalStep_iff {M W : Type*} (mp : MPrefsSingle M W)
    (wp : WPrefsSingle M W) (P : Set (M × W)) (m : M) (w : W) :
    (m, w) ∈ proposalStep mp wp P ↔
      (mp m).lt (some w) none ∧ ∀ v, (mp m).lt (some v) (some w) → rejects wp P m v :=
  Iff.rfl

private theorem proposalStep_proposals {M W : Type*} (mp : MPrefsSingle M W)
    (wp : WPrefsSingle M W) : proposalStep mp wp (proposals mp wp) = proposals mp wp :=
  (proposalStep mp wp).map_lfp

/-- **The proposal pairs form a partial matching.** At the fixed point, the pairs `(m, w)` that
`m` proposed and `w` does not reject are the graph of a partial bijection. -/
theorem exists_proposalMatching (mp : MPrefsSingle M W) (wp : WPrefsSingle M W) :
    ∃ μ : M ≃. W, ∀ m w, μ m = some w ↔
      (m, w) ∈ proposals mp wp ∧ ¬ rejects wp (proposals mp wp) m w := by
  have hP := proposalStep_proposals mp wp
  have huniqM : ∀ (m : M) (w₁ w₂ : W), (m, w₁) ∈ proposals mp wp →
      ¬ rejects wp (proposals mp wp) m w₁ → (m, w₂) ∈ proposals mp wp →
      ¬ rejects wp (proposals mp wp) m w₂ → w₁ = w₂ := by
    intro m w₁ w₂ h₁ hr₁ h₂ hr₂
    by_contra hne
    have hne' : (some w₁ : Option W) ≠ some w₂ := fun e => hne (Option.some_inj.mp e)
    rcases (mp m).total hne' with hlt | hlt
    · rw [← hP, mem_proposalStep_iff] at h₂
      exact hr₁ (h₂.2 w₁ hlt)
    · rw [← hP, mem_proposalStep_iff] at h₁
      exact hr₂ (h₁.2 w₂ hlt)
  have huniqW : ∀ (w : W) (m₁ m₂ : M), (m₁, w) ∈ proposals mp wp →
      ¬ rejects wp (proposals mp wp) m₁ w → (m₂, w) ∈ proposals mp wp →
      ¬ rejects wp (proposals mp wp) m₂ w → m₁ = m₂ := by
    intro w m₁ m₂ h₁ hr₁ h₂ hr₂
    by_contra hne
    have hne' : (some m₁ : Option M) ≠ some m₂ := fun e => hne (Option.some_inj.mp e)
    rcases (wp w).total hne' with hlt | hlt
    · exact hr₂ (Or.inr ⟨m₁, h₁, hlt⟩)
    · exact hr₁ (Or.inr ⟨m₂, h₂, hlt⟩)
  have hexM : ∀ m : M, ∃ p : Option W, ∀ w : W,
      p = some w ↔ ((m, w) ∈ proposals mp wp ∧ ¬ rejects wp (proposals mp wp) m w) := by
    intro m
    rcases Classical.em (∃ w : W,
      (m, w) ∈ proposals mp wp ∧ ¬ rejects wp (proposals mp wp) m w) with h | h
    · obtain ⟨w₀, h₀, hr₀⟩ := h
      refine ⟨some w₀, fun w => ⟨fun he => ?_, fun hq => ?_⟩⟩
      · obtain rfl := Option.some_inj.mp he
        exact ⟨h₀, hr₀⟩
      · congr 1
        exact huniqM m w₀ w h₀ hr₀ hq.1 hq.2
    · refine ⟨none, fun w => ⟨fun he => ?_, fun hq => ?_⟩⟩
      · exact absurd he.symm (Option.some_ne_none w)
      · exact absurd ⟨w, hq⟩ h
  have hexW : ∀ w : W, ∃ q : Option M, ∀ m : M,
      q = some m ↔ ((m, w) ∈ proposals mp wp ∧ ¬ rejects wp (proposals mp wp) m w) := by
    intro w
    rcases Classical.em (∃ m : M,
      (m, w) ∈ proposals mp wp ∧ ¬ rejects wp (proposals mp wp) m w) with h | h
    · obtain ⟨m₀, h₀, hr₀⟩ := h
      refine ⟨some m₀, fun m => ⟨fun he => ?_, fun hq => ?_⟩⟩
      · obtain rfl := Option.some_inj.mp he
        exact ⟨h₀, hr₀⟩
      · congr 1
        exact huniqW w m₀ m h₀ hr₀ hq.1 hq.2
    · refine ⟨none, fun m => ⟨fun he => ?_, fun hq => ?_⟩⟩
      · exact absurd he.symm (Option.some_ne_none m)
      · exact absurd ⟨m, hq⟩ h
  choose fM hfM using hexM
  choose fW hfW using hexW
  refine ⟨PEquiv.mk fM fW (fun m w => ?_), fun m w => ?_⟩
  · rw [hfW w m, hfM m w]
  · exact hfM m w

/-- **The proposal matching.** Each man is matched to the woman he proposed to and who does
not reject him at the fixed point of cumulative proposals, and is single if there is none. -/
noncomputable def proposalMatching (mp : MPrefsSingle M W) (wp : WPrefsSingle M W) :
    M ≃. W :=
  Classical.choose (exists_proposalMatching mp wp)

theorem proposalMatching_eq_some_iff (mp : MPrefsSingle M W) (wp : WPrefsSingle M W)
    (m : M) (w : W) : proposalMatching mp wp m = some w ↔
      (m, w) ∈ proposals mp wp ∧ ¬ rejects wp (proposals mp wp) m w := by
  exact Classical.choose_spec (exists_proposalMatching mp wp) m w

/-- **The proposal matching is stable** (Gale and Shapley 1962, §§3–4; Roth 2008, §1, the
proof of Theorem 1). For finite sides `M` and `W`, it is individually rational and no man
and woman prefer each other to their partners. -/
theorem isStableSingle_proposalMatching [Finite M] [Finite W] (mp : MPrefsSingle M W)
    (wp : WPrefsSingle M W) : IsStableSingle mp wp (proposalMatching mp wp) := by
  have hP := proposalStep_proposals mp wp
  have hfavM : ∀ m : M, ∃ p ∈ available wp (proposals mp wp) m,
      (∀ q ∈ available wp (proposals mp wp) m, ¬ (mp m).lt q p) ∧
        proposalMatching mp wp m = p := by
    intro m
    obtain ⟨p, hp, hbest⟩ := exists_favorite (mp m) (available wp (proposals mp wp) m) trivial
    refine ⟨p, hp, hbest, ?_⟩
    rcases p with _ | w
    · rcases hpm : proposalMatching mp wp m with _ | w
      · rfl
      · rw [proposalMatching_eq_some_iff] at hpm
        have hmem : (some w : Option W) ∈ available wp (proposals mp wp) m := hpm.2
        have h1 := hbest (some w) hmem
        rw [← hP, mem_proposalStep_iff] at hpm
        exact (h1 hpm.1.1).elim
    · have hpair : (m, w) ∈ proposals mp wp ∧ ¬ rejects wp (proposals mp wp) m w :=
        (man_favorite_iff mp wp hP (w := w) hp hbest).mp rfl
      exact (proposalMatching_eq_some_iff mp wp m w).mpr hpair
  have hfavW : ∀ w : W, ∃ q ∈ offers (proposals mp wp) w,
      (∀ r ∈ offers (proposals mp wp) w, ¬ (wp w).lt r q) ∧
        (proposalMatching mp wp).symm w = q := by
    intro w
    obtain ⟨q, hq, hbest⟩ := exists_favorite (wp w) (offers (proposals mp wp) w) trivial
    refine ⟨q, hq, hbest, ?_⟩
    rcases q with _ | m
    · rcases hqw : (proposalMatching mp wp).symm w with _ | m
      · rfl
      · rw [(proposalMatching mp wp).eq_some_iff] at hqw
        rw [proposalMatching_eq_some_iff] at hqw
        have hmem : (some m : Option M) ∈ offers (proposals mp wp) w := hqw.1
        have h1 := hbest (some m) hmem
        have hact : (wp w).lt (some m) none := by
          by_contra hcon
          exact hqw.2 (Or.inl hcon)
        exact (h1 hact).elim
    · have hpair : (m, w) ∈ proposals mp wp ∧ ¬ rejects wp (proposals mp wp) m w :=
        (woman_favorite_iff wp (m := m) hq hbest).mp rfl
      rw [(proposalMatching mp wp).eq_some_iff]
      exact (proposalMatching_eq_some_iff mp wp m w).mpr hpair
  refine ⟨fun m => ?_, fun w => ?_, fun m w => ?_⟩
  · obtain ⟨p, _, hbest, hpm⟩ := hfavM m
    rw [hpm]
    exact hbest none trivial
  · obtain ⟨q, _, hbest, hqw⟩ := hfavW w
    rw [hqw]
    exact hbest none trivial
  · rintro ⟨hm, hw⟩
    obtain ⟨p, _, hbestM, hpm⟩ := hfavM m
    obtain ⟨q, hq, hbestW, hqw⟩ := hfavW w
    have hre : rejects wp (proposals mp wp) m w := by
      by_contra hnrej
      have hmem : (some w : Option W) ∈ available wp (proposals mp wp) m := hnrej
      rw [hpm] at hm
      exact hbestM (some w) hmem hm
    rcases hre with hacc | ⟨t, htP, hlt⟩
    · rw [hqw] at hw
      rcases q with _ | t
      · exact hacc hw
      · have hpair : (t, w) ∈ proposals mp wp ∧ ¬ rejects wp (proposals mp wp) t w :=
          (woman_favorite_iff wp (m := t) hq hbestW).mp rfl
        have hact : (wp w).lt (some t) none := by
          by_contra hcon
          exact hpair.2 (Or.inl hcon)
        exact hacc ((wp w).trans hw hact)
    · have hmem : (some t : Option M) ∈ offers (proposals mp wp) w := htP
      rw [hqw] at hw
      exact hbestW (some t) hmem ((wp w).trans hlt hw)

/-! ## Optimality -/

variable {mp : MPrefsSingle M W} {wp : WPrefsSingle M W} {μ ν : M ≃. W}

/-- **Men propose only to women at least as good as a stable partner.** If `ν` is stable and
man `m` proposed to woman `w` at the fixed point, then `m` does not prefer his partner in `ν`
to `w`. -/
theorem not_lt_of_mem_proposals (hν : IsStableSingle mp wp ν) {m : M} {w : W}
    (h : (m, w) ∈ proposals mp wp) : ¬ (mp m).lt (ν m) (some w) := by
  have hstep : proposalStep mp wp {x : M × W | ¬ (mp x.1).lt (ν x.1) (some x.2)} ≤
      {x : M × W | ¬ (mp x.1).lt (ν x.1) (some x.2)} := by
    intro x hx
    obtain ⟨m, w⟩ := x
    rw [mem_proposalStep_iff] at hx
    obtain ⟨hacc, hrej⟩ := hx
    change ¬ (mp m).lt (ν m) (some w)
    intro hlt
    rcases hνm : ν m with _ | u
    · rw [hνm] at hlt
      exact (mp m).irrefl none ((mp m).trans hlt hacc)
    · rw [hνm] at hlt
      have hre := hrej u hlt
      rcases hre with hacc' | ⟨t, htP, hltu⟩
      · have hsym : ν.symm u = some m := ν.eq_some_iff.2 hνm
        rcases (wp u).total (Option.some_ne_none m) with h | h
        · exact hacc' h
        · have hIR := hν.2.1 u
          rw [hsym] at hIR
          exact hIR h
      · have hsym : ν.symm u = some m := ν.eq_some_iff.2 hνm
        have hmem : ¬ (mp t).lt (ν t) (some u) := htP
        have hne : ν t ≠ some u := by
          intro he
          have hsym' : ν.symm u = some t := ν.eq_some_iff.2 he
          rw [hsym] at hsym'
          have hmt : m = t := Option.some_inj.mp hsym'
          rw [hmt] at hltu
          exact (wp u).irrefl (some t) hltu
        rcases (mp t).total hne with h | h
        · exact hmem h
        · have hw' : (wp u).lt (some t) (ν.symm u) := by
            rw [hsym]
            exact hltu
          exact hν.2.2 t u ⟨h, hw'⟩
  have hle := (proposalStep mp wp).lfp_le hstep
  exact hle h

/-- **No man is rejected by a stable partner** (Gale and Shapley 1962, §5; Roth 2008, §1, the
proof of Theorem 2: "no man
is ever rejected by a woman who could be matched to him at a stable matching"). If `ν` is
stable and matches `m` with `w`, then `w` does not reject `m` at the fixed point. -/
theorem not_rejects_of_isStableSingle (hν : IsStableSingle mp wp ν) {m : M} {w : W}
    (h : ν m = some w) : ¬ rejects wp (proposals mp wp) m w := by
  intro hre
  rcases hre with hacc | ⟨t, htP, hltu⟩
  · have hsym : ν.symm w = some m := ν.eq_some_iff.2 h
    rcases (wp w).total (Option.some_ne_none m) with h2 | h2
    · exact hacc h2
    · have hIR := hν.2.1 w
      rw [hsym] at hIR
      exact hIR h2
  · have hsym : ν.symm w = some m := ν.eq_some_iff.2 h
    have hmem : ¬ (mp t).lt (ν t) (some w) := not_lt_of_mem_proposals hν htP
    have hne : ν t ≠ some w := by
      intro he
      have hsym' : ν.symm w = some t := ν.eq_some_iff.2 he
      rw [hsym] at hsym'
      have hmt : m = t := Option.some_inj.mp hsym'
      rw [hmt] at hltu
      exact (wp w).irrefl (some t) hltu
    rcases (mp t).total hne with h2 | h2
    · exact hmem h2
    · have hw' : (wp w).lt (some t) (ν.symm w) := by
        rw [hsym]
        exact hltu
      exact hν.2.2 t w ⟨h2, hw'⟩

/-- **Proposer optimality** (Gale and Shapley, *Amer. Math. Monthly* 69 (1962), §5,
Theorem 2; Roth 2008, §1, Theorem 2). With `W` finite, no stable matching gives a man a
partner, or being single, that he prefers to his partner in the proposal matching. -/
theorem proposalMatching_proposer_optimal [Finite W] (hν : IsStableSingle mp wp ν) (m : M) :
    ¬ (mp m).lt (ν m) (proposalMatching mp wp m) := by
  rcases hpm : proposalMatching mp wp m with _ | w
  · intro hlt
    rcases hνm : ν m with _ | w
    · rw [hνm] at hlt
      exact (mp m).irrefl none hlt
    · rw [hνm] at hlt
      have hnrej : ¬ rejects wp (proposals mp wp) m w := not_rejects_of_isStableSingle hν hνm
      obtain ⟨p, hp, hbest⟩ := exists_favorite (mp m) (available wp (proposals mp wp) m) trivial
      rcases p with _ | u
      · have hmem : (some w : Option W) ∈ available wp (proposals mp wp) m := hnrej
        exact hbest (some w) hmem hlt
      · have hP := proposalStep_proposals mp wp
        have hpair : (m, u) ∈ proposals mp wp ∧ ¬ rejects wp (proposals mp wp) m u :=
          (man_favorite_iff mp wp hP (w := u) hp hbest).mp rfl
        have hmu : proposalMatching mp wp m = some u :=
          (proposalMatching_eq_some_iff mp wp m u).mpr hpair
        rw [hmu] at hpm
        exact absurd hpm (Option.some_ne_none u)
  · rw [proposalMatching_eq_some_iff] at hpm
    exact not_lt_of_mem_proposals hν hpm.1

/-- **Opposition of interests.** If `ν` is stable and no man prefers his partner in `ν` to his
partner in `μ`, then no woman prefers her partner in `μ` to her partner in `ν`. -/
theorem not_lt_symm_of_forall_not_lt (hν : IsStableSingle mp wp ν)
    (h : ∀ m, ¬ (mp m).lt (ν m) (μ m)) (w : W) : ¬ (wp w).lt (μ.symm w) (ν.symm w) := by
  intro hw
  rcases hsym : μ.symm w with _ | m
  · rw [hsym] at hw
    exact hν.2.1 w hw
  · rw [hsym] at hw
    have hμm : μ m = some w := μ.eq_some_iff.1 hsym
    have hnm := h m
    rw [hμm] at hnm
    have hne : ν m ≠ some w := by
      intro he
      have hsym' : ν.symm w = some m := ν.eq_some_iff.2 he
      rw [hsym'] at hw
      exact (wp w).irrefl (some m) hw
    rcases (mp m).total hne with hlt | hlt
    · exact hnm hlt
    · exact hν.2.2 m w ⟨hlt, hw⟩

/-- **Receiver pessimality** (the endpoints corollary of the lattice theorem of Conway, as
reported in Knuth, *Mariages stables* (1976) and in Roth 2008, §2.1, Theorem 3, with the
sides exchanged). With `W` finite, no stable matching gives a woman a partner, or being
single, that she likes less than her partner in the proposal matching. -/
theorem proposalMatching_receiver_pessimal [Finite W] (hν : IsStableSingle mp wp ν) (w : W) :
    ¬ (wp w).lt ((proposalMatching mp wp).symm w) (ν.symm w) := by
  exact not_lt_symm_of_forall_not_lt hν (fun m => proposalMatching_proposer_optimal hν m) w

/-- **Women-optimality of the women-proposing matching** (Gale and Shapley 1962, §5,
Theorem 2; Roth 2008, §1, Theorem 2, the W-optimal stable matching). With `M` finite, no
stable matching gives a woman a partner, or being single, that she prefers to her partner
when the women propose. -/
theorem proposalMatching_swap_woman_optimal [Finite M] (hν : IsStableSingle mp wp ν) (w : W) :
    ¬ (wp w).lt (ν.symm w) (proposalMatching wp mp w) := by
  have hν' : IsStableSingle wp mp ν.symm := (isStableSingle_symm_iff mp wp ν).mpr hν
  exact proposalMatching_proposer_optimal hν' w

/-! ## The men-optimal stable matching -/

/-- **Men-optimal stable matching with singles.** A stable matching that every man likes at
least as well as every stable matching (Gale and Shapley 1962, §5, Theorem 2; Roth 2008,
§1, Theorem 2). -/
def IsManOptimalStableSingle (mp : MPrefsSingle M W) (wp : WPrefsSingle M W) (μ : M ≃. W) :
    Prop :=
  IsStableSingle mp wp μ ∧ ∀ ν, IsStableSingle mp wp ν → ∀ m, ¬ (mp m).lt (ν m) (μ m)

/-- **The proposal matching is the men-optimal stable matching** (Gale and Shapley 1962, §5,
Theorem 2; Roth 2008, §1, Theorem 2). In a finite market with singles, the proposal matching
is stable, and every man likes it at least as well as every stable matching. -/
theorem isManOptimalStableSingle_proposalMatching [Finite M] [Finite W]
    (mp : MPrefsSingle M W) (wp : WPrefsSingle M W) :
    IsManOptimalStableSingle mp wp (proposalMatching mp wp) := by
  exact ⟨isStableSingle_proposalMatching mp wp,
    fun ν hν m => proposalMatching_proposer_optimal hν m⟩

/-- **Uniqueness of the men-optimal stable matching**: preferences are strict. -/
theorem IsManOptimalStableSingle.eq (hμ : IsManOptimalStableSingle mp wp μ)
    (hν : IsManOptimalStableSingle mp wp ν) : μ = ν := by
  apply PEquiv.ext
  intro m
  by_contra hne
  rcases (mp m).total hne with hlt | hlt
  · exact hν.2 μ hμ.1 m hlt
  · exact hμ.2 ν hν.1 m hlt

/-- **Every finite market with singles has a men-optimal stable matching** (Gale and Shapley
1962, §5, Theorem 2; Roth 2008, §1, Theorem 2). -/
theorem exists_isManOptimalStableSingle [Finite M] [Finite W] (mp : MPrefsSingle M W)
    (wp : WPrefsSingle M W) : ∃ μ, IsManOptimalStableSingle mp wp μ := by
  exact ⟨proposalMatching mp wp, isManOptimalStableSingle_proposalMatching mp wp⟩

end MathlibExt.GameTheory.Matching.RuralHospitals
