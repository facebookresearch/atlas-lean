/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.RuralHospitals

/-! # A stable rule that is strategy-proof for men is men-optimal

Fix the women's preference lists in a finite two-sided matching market with singles.
`MetaMathlibExt.stable_strategyproof_for_men_is_men_optimal` says that a matching rule
which assigns a stable matching to every profile of men's lists, and is strategy-proof
for every man, always returns a men-optimal stable matching: no man strictly prefers
any stable matching to the rule's pick. The proof splits on the preferred stable
matching: if it leaves the man single, individual rationality of the rule's stable
pick gives an immediate contradiction; if it matches him to some `w`, the truncation
argument applies — he could deviate to the truncated list at `w`, ranking only that
partner acceptable, and profit: the rural hospitals theorem keeps him matched after
the deviation, and individual rationality then forces his deviated match to be that
partner.

## Main results

- `MetaMathlibExt.stable_strategyproof_for_men_is_men_optimal`: a stable rule that is
  strategy-proof for men is men-optimal.

## Implementation notes

The proof is supported by private helpers, which are not part of the public
interface: a truncated preference list ranking a chosen partner first, remaining
single second, and every other partner below single, together with three facts
about it (the chosen partner outranks every other option, single outranks every
partner other than the chosen one, and nothing outranks the chosen partner), plus
asymmetry of strict total orders from irreflexivity and transitivity.

## References

- Itai Ashlagi and Yannai A. Gonczarowski, *Stable matching mechanisms are not
obviously strategy-proof*, Journal of Economic Theory (2018), Section 2.3, Theorem 1
(attributed there to Gale and Sotomayor 1985 and Chen et al. 2016).
`https://doi.org/10.1016/j.jet.2018.07.001`
-/

namespace MetaMathlibExt

@[expose] public section

open MathlibExt.GameTheory.Matching.RuralHospitals (MPrefsSingle WPrefsSingle IsStableSingle)
open MathlibExt.Order (StrictTotalOrder)

/-- **Asymmetry of a strict total order**: if `a`
is strictly below `b`, then `b` is not strictly below `a`, by irreflexivity and
transitivity. -/
private theorem not_lt_of_lt {α : Type*} (T : StrictTotalOrder α) {a b : α}
    (h : T.lt a b) : ¬ T.lt b a :=
  fun h' => T.irrefl _ (T.trans h' h)

/-- **Truncated preference list**: the strict total
order on `Option W` that ranks `some w` first, remaining single (`none`) second, and
every other partner below single, keeping the relative order of `T` among them. -/
private def truncateOrder {W : Type*} (T : StrictTotalOrder (Option W)) (w : W) :
    StrictTotalOrder (Option W) where
  lt a b :=
    (a = some w ∧ b ≠ some w) ∨
      (a = none ∧ ∃ w', b = some w' ∧ w' ≠ w) ∨
      (a ≠ some w ∧ a ≠ none ∧ b ≠ some w ∧ b ≠ none ∧ T.lt a b)
  irrefl a h := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨-, -, -, -, h5⟩
    · exact h2 h1
    · obtain ⟨w', rfl, -⟩ := h2
      exact Option.some_ne_none w' h1
    · exact T.irrefl a h5
  trans {a b c} h₁ h₂ := by
    rcases h₁ with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b, h1c, h1d, h1e⟩
    · rcases h₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b, h2c, h2d, h2e⟩
      · exact absurd h2a h1b
      · obtain ⟨w', h3, hw'⟩ := h2b
        refine Or.inl ⟨h1a, ?_⟩
        rw [h3]
        exact fun e => hw' (Option.some_injective _ e)
      · exact Or.inl ⟨h1a, h2c⟩
    · rcases h₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b, h2c, h2d, h2e⟩
      · obtain ⟨w₁, hb, hw₁⟩ := h1b
        exact absurd (Option.some_injective _ (hb.symm.trans h2a)) hw₁
      · obtain ⟨w₁, hb, -⟩ := h1b
        exact absurd (hb.symm.trans h2a) (Option.some_ne_none w₁)
      · rcases c with _ | w'
        · exact absurd rfl h2d
        · exact Or.inr (Or.inl ⟨h1a, w', rfl, fun e => h2c (congrArg some e)⟩)
    · rcases h₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b, h2c, h2d, h2e⟩
      · exact absurd h2a h1c
      · exact absurd h2a h1d
      · exact Or.inr (Or.inr ⟨h1a, h1b, h2c, h2d, T.trans h1e h2e⟩)
  total {a b} h := by
    rcases a with _ | a'
    · rcases b with _ | b'
      · exact absurd rfl h
      · by_cases hb : b' = w
        · subst hb
          exact Or.inr (Or.inl ⟨rfl, fun e => Option.some_ne_none b' e.symm⟩)
        · exact Or.inl (Or.inr (Or.inl ⟨rfl, b', rfl, hb⟩))
    · rcases b with _ | b'
      · by_cases ha : a' = w
        · subst ha
          exact Or.inl (Or.inl ⟨rfl, fun e => Option.some_ne_none a' e.symm⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, a', rfl, ha⟩))
      · by_cases ha : a' = w
        · by_cases hb : b' = w
          · subst ha
            subst hb
            exact absurd rfl h
          · subst ha
            exact Or.inl (Or.inl ⟨rfl, fun e => hb (Option.some_injective _ e)⟩)
        · by_cases hb : b' = w
          · subst hb
            exact Or.inr (Or.inl ⟨rfl, fun e => ha (Option.some_injective _ e)⟩)
          · rcases T.total h with hlt | hlt
            · exact Or.inl (Or.inr (Or.inr
                ⟨fun e => ha (Option.some_injective _ e), Option.some_ne_none a',
                  fun e => hb (Option.some_injective _ e), Option.some_ne_none b', hlt⟩))
            · exact Or.inr (Or.inr (Or.inr
                ⟨fun e => hb (Option.some_injective _ e), Option.some_ne_none b',
                  fun e => ha (Option.some_injective _ e), Option.some_ne_none a', hlt⟩))

/-- **The truncated partner is top-ranked**:
in the truncated list, `some w` is strictly preferred to every other option. -/
private theorem truncateOrder_lt_top {W : Type*} (T : StrictTotalOrder (Option W))
    (w : W) (y : Option W) (hy : y ≠ some w) : (truncateOrder T w).lt (some w) y :=
  Or.inl ⟨rfl, hy⟩

/-- **Every other partner is unacceptable**:
in the truncated list, remaining single is strictly preferred to every option other
than `some w` and single itself. -/
private theorem truncateOrder_lt_none {W : Type*} (T : StrictTotalOrder (Option W))
    (w : W) (y : Option W) (hy1 : y ≠ some w) (hy2 : y ≠ none) :
    (truncateOrder T w).lt none y := by
  rcases y with _ | w'
  · exact absurd rfl hy2
  · exact Or.inr (Or.inl ⟨rfl, w', rfl, fun e => hy1 (congrArg some e)⟩)

/-- **Nothing outranks the truncated partner**:
in the truncated list, no option is strictly preferred to `some w`. -/
private theorem truncateOrder_not_lt_top {W : Type*} (T : StrictTotalOrder (Option W))
    (w : W) (y : Option W) : ¬ (truncateOrder T w).lt y (some w) := by
  by_cases hy : y = some w
  · subst hy
    exact (truncateOrder T w).irrefl _
  · exact not_lt_of_lt _ (truncateOrder_lt_top T w y hy)

open scoped Classical in
/-- **A stable rule that is strategy-proof for men is men-optimal.** Fix, in a finite
two-sided matching market with singles, the women's preference lists `wp` over the men.
Let `C` be a matching rule that assigns to every profile `mp` of men's lists a stable
matching `C mp`. If `C` is strategy-proof for every man — no man ever strictly prefers,
under his true lists, the partner he gets by unilaterally misreporting his lists — then
for every profile `mp`, every man weakly prefers `C mp` to every stable matching, so
`C mp` is the men-optimal stable matching.

Both sides are assumed finite, the source's standing hypothesis. Lists may be incomplete:
each side ranks remaining single (`none`) among the options. `a` before `b` in a list
means `a` is preferred, so weak preference of `x` to `y` is stated as `¬ lt y x`.

Source: Itai Ashlagi and Yannai A. Gonczarowski, *Stable matching mechanisms are not
obviously strategy-proof*, Journal of Economic Theory (2018), Section 2.3, Theorem 1
(attributed there to Gale and Sotomayor 1985 and Chen et al. 2016).
`https://doi.org/10.1016/j.jet.2018.07.001` -/
public theorem stable_strategyproof_for_men_is_men_optimal
    {M W : Type _} [Finite M] [Finite W]
    (wp : WPrefsSingle M W) (C : MPrefsSingle M W → (M ≃. W))
    (hC : ∀ mp : MPrefsSingle M W, IsStableSingle mp wp (C mp))
    (hSP : ∀ (m : M) (mp mp' : MPrefsSingle M W),
      (∀ m' : M, m' ≠ m → mp' m' = mp m') →
      ¬ (mp m).lt ((C mp') m) ((C mp) m)) :
    ∀ (mp : MPrefsSingle M W) (μ : M ≃. W),
      IsStableSingle mp wp μ → ∀ m : M, ¬ (mp m).lt (μ m) ((C mp) m) := by
  intro mp μ hμ m hlt
  rcases hμm : μ m with _ | w
  · rw [hμm] at hlt
    exact (hC mp).1 m hlt
  · set mp' : MPrefsSingle M W := Function.update mp m (truncateOrder (mp m) w)
      with hmp'
    have hdev : ∀ m' : M, m' ≠ m → mp' m' = mp m' := fun m' hm' => by
      rw [hmp']
      exact Function.update_of_ne hm' _ _
    have hmpm : mp' m = truncateOrder (mp m) w := by
      rw [hmp']
      exact Function.update_self _ _ _
    have hμ' : IsStableSingle mp' wp μ := by
      refine ⟨?_, hμ.2.1, ?_⟩
      · intro m'
        by_cases hm' : m' = m
        · subst hm'
          rw [hmpm, hμm]
          exact truncateOrder_not_lt_top (mp m') w none
        · rw [hdev m' hm']
          exact hμ.1 m'
      · intro m' w' hblock
        by_cases hm' : m' = m
        · subst hm'
          rw [hmpm, hμm] at hblock
          exact (truncateOrder_not_lt_top (mp m') w (some w')) hblock.1
        · rw [hdev m' hm'] at hblock
          exact hμ.2.2 m' w' hblock
    have hC' : IsStableSingle mp' wp (C mp') := hC mp'
    have hiff :=
      MathlibExt.GameTheory.Matching.RuralHospitals.isSome_iff_of_isStableSingle hμ' hC' m
    rw [hμm] at hiff
    obtain ⟨w'', hw''⟩ := Option.isSome_iff_exists.1 (hiff.1 rfl)
    have hIR := hC'.1 m
    rw [hmpm, hw''] at hIR
    have hww : w'' = w := by
      by_contra hne
      exact hIR (truncateOrder_lt_none (mp m) w (some w'')
        (fun e => hne (Option.some_injective _ e)) (Option.some_ne_none w''))
    have hsp := hSP m mp mp' hdev
    rw [hw'', hww, ← hμm] at hsp
    exact hsp hlt

end

end MetaMathlibExt
