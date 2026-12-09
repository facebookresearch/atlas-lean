/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.SignalStrengthening

/-!
# The strengthening calculus for signal comparisons

Join has the trivial signal as a right identity and is associative. The first fact gives
containment, and with associativity it gives idempotence. Monotonicity follows directly from
the definition, and the sandwich property follows from idempotence and monotonicity.

The private lemmas
`MathlibExt.Economics.SignalStrengtheningWanted.signal_ext`,
`MathlibExt.Economics.SignalStrengtheningWanted.join_trivial`, and
`MathlibExt.Economics.SignalStrengtheningWanted.join_assoc` establish the partition facts.
`MathlibExt.Economics.SignalStrengtheningWanted.strengthening_subset` and
`MathlibExt.Economics.SignalStrengtheningWanted.strengthening_mono` establish containment
and monotonicity.

## Main results

* `MathlibExt.Economics.SignalStrengtheningWanted.signalStrengthening_properties` proves
  the four properties for arbitrary relations on signals over a nonempty finite state space.

## References

* B. Brooks, A. Frankel and E. Kamenica, *Comparisons of signals*,
  American Economic Review 114(9) (2024), 2981–3006,
  https://doi.org/10.1257/aer.20230430: Section I (signals, realizations,
  the join), Section IV (strengthening and its properties (i)–(iii)) and
  Lemma 1.
-/

@[expose] public section

open scoped Set

namespace MathlibExt.Economics.SignalStrengtheningWanted

open Domains.Economics.SignalStrengthening

private theorem signal_ext (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (π π' : Signal Ω) (h : π.realizations = π'.realizations) : π = π' := by
  cases π
  cases π'
  cases h
  rfl

private theorem join_trivial (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (π : Signal Ω) : Signal.join Ω π (Signal.trivial Ω) = π := by
  classical
  apply signal_ext
  ext u
  simp only [Signal.join, Signal.trivial, joinRealizations, Finset.mem_filter,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨s, t⟩, hst, rfl⟩, _⟩
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
    obtain rfl := Finset.mem_singleton.mp ht
    simpa only [Set.inter_eq_left.mpr (π.mem_subset s hs)] using hs
  · intro hu
    exact ⟨⟨(u, _), Finset.mem_product.mpr ⟨hu, Finset.mem_singleton_self _⟩,
      Set.inter_eq_left.mpr (π.mem_subset u hu)⟩, π.mem_nonempty u hu⟩

private theorem join_assoc (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (π π' π'' : Signal Ω) :
    Signal.join Ω (Signal.join Ω π π') π'' =
      Signal.join Ω π (Signal.join Ω π' π'') := by
  classical
  apply signal_ext
  ext u
  simp only [Signal.join, joinRealizations, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨v, r⟩, hvr, rfl⟩, hne⟩
    obtain ⟨hv, hr⟩ := Finset.mem_product.mp hvr
    obtain ⟨hv, _⟩ := Finset.mem_filter.mp hv
    obtain ⟨⟨s, t⟩, hst, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
    refine ⟨⟨(s, t ∩ r), Finset.mem_product.mpr ⟨hs, ?_⟩,
      (Set.inter_assoc s t r).symm⟩, hne⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨(t, r), Finset.mem_product.mpr ⟨ht, hr⟩, rfl⟩,
      hne.mono (fun x (hx : x ∈ (s ∩ t) ∩ r) => ⟨hx.1.2, hx.2⟩)⟩
  · rintro ⟨⟨⟨s, v⟩, hsv, rfl⟩, hne⟩
    obtain ⟨hs, hv⟩ := Finset.mem_product.mp hsv
    obtain ⟨hv, _⟩ := Finset.mem_filter.mp hv
    obtain ⟨⟨t, r⟩, htr, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨ht, hr⟩ := Finset.mem_product.mp htr
    refine ⟨⟨(s ∩ t, r), Finset.mem_product.mpr ⟨?_, hr⟩,
      Set.inter_assoc s t r⟩, hne⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨(s, t), Finset.mem_product.mpr ⟨hs, ht⟩, rfl⟩,
      hne.mono (fun x (hx : x ∈ s ∩ (t ∩ r)) => ⟨hx.1, hx.2.1⟩)⟩

private theorem strengthening_subset (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (P : Signal Ω → Signal Ω → Prop) (π π' : Signal Ω)
    (h : strengthening Ω P π π') : P π π' := by
  simpa only [join_trivial] using h (Signal.trivial Ω)

private theorem strengthening_mono (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (P P' : Signal Ω → Signal Ω → Prop)
    (h : ∀ π π', P π π' → P' π π') (π π' : Signal Ω)
    (hπ : strengthening Ω P π π') : strengthening Ω P' π π' := by
  intro πh
  exact h _ _ (hπ πh)

/-- **Strengthening of signal comparisons** (Brooks–Frankel–Kamenica,
*Comparisons of signals*, Section IV, properties (i)–(iii), and Lemma 1). For
relations on signals: the strengthening is contained in the original relation,
strengthening is idempotent, inclusion of relations is preserved under
strengthening, and a relation sandwiched between a strengthening and its
original relation has the same strengthening. -/
public theorem signalStrengthening_properties (Ω : Type*) [Fintype Ω]
    [Nonempty Ω] (P P' Q : Signal Ω → Signal Ω → Prop) :
    (∀ π π', strengthening Ω P π π' → P π π') ∧
      (strengthening Ω (strengthening Ω P) = strengthening Ω P) ∧
      ((∀ π π', P π π' → P' π π') →
        ∀ π π', strengthening Ω P π π' → strengthening Ω P' π π') ∧
      (((∀ π π', strengthening Ω Q π π' → P π π') ∧
        (∀ π π', P π π' → Q π π')) →
        strengthening Ω P = strengthening Ω Q)
    := by
  have hidem (R : Signal Ω → Signal Ω → Prop) :
      strengthening Ω (strengthening Ω R) = strengthening Ω R := by
    funext π π'
    apply propext
    constructor
    · exact strengthening_subset Ω (strengthening Ω R) π π'
    · intro h πh πk
      simpa only [join_assoc] using h (Signal.join Ω πh πk)
  refine ⟨strengthening_subset Ω P, hidem P, strengthening_mono Ω P P', ?_⟩
  rintro ⟨hQP, hPQ⟩
  funext π π'
  apply propext
  constructor
  · exact strengthening_mono Ω P Q hPQ π π'
  · intro h
    have hh : strengthening Ω (strengthening Ω Q) π π' := by
      simpa only [hidem Q] using h
    exact strengthening_mono Ω (strengthening Ω Q) P hQP π π' hh

end MathlibExt.Economics.SignalStrengtheningWanted
