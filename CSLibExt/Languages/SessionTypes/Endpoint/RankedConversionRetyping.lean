/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.SessionTypes.Endpoint.RankedConversionTyping
public import CSLibExt.Languages.SessionTypes.Endpoint.ContextEquivalence

/-! # Actual equivalent-context preservation of every static guard -/

@[expose] public section

namespace Cslib.SessionTypes.Endpoint

/-- Same domains, literal cap ranks and actual done equivalence preserve GuardMin. -/
theorem GuardMin.retype {Δ Ξ : Context} {e : Key} {k : Nat} (hg : GuardMin Δ e k)
    (he : ContextEquivalent Δ Ξ) : GuardMin Ξ e k := by
  intro d c hc ha hd
  obtain ⟨v, hv, hr⟩ := he.symm.lookup hc
  have hvactive : v.protocol.unfold ≠ .done := fun hdone => ha (hr.2.done_iff.mpr hdone)
  rw [hr.1]
  exact hg d v hv hvactive hd

/-- If `ContextEquivalent Δ Ξ`, `Δ` binds `e` to `c` with `c.protocol.unfold = X` and
`GuardMin Δ e c.rank`, then `Ξ` binds `e` to some `c'` of the same rank with
`GuardMin Ξ e c'.rank`, whose unfolding `u` head-matches `X` up to tree equivalence. -/
private theorem ContextEquivalent.lookup_head {Δ Ξ : Context} {e : Key} {c : Capability}
    {X : Protocol} (he : ContextEquivalent Δ Ξ) (hg : GuardMin Δ e c.rank)
    (hc : Δ.lookup e = some c) (hh : c.protocol.unfold = X) :
    ∃ c' u, Ξ.lookup e = some c' ∧ c'.protocol.unfold = u ∧ c.rank = c'.rank ∧
      GuardMin Ξ e c'.rank ∧ HeadMatch Protocol.TreeEquiv X u := by
  obtain ⟨c', hc', hr⟩ := he.lookup hc
  have hm : HeadMatch Protocol.TreeEquiv X c'.protocol.unfold := hh ▸ hr.2.head
  exact ⟨c', c'.protocol.unfold, hc', rfl, hr.1, by rw [← hr.1]; exact hg.retype he, hm⟩

namespace Conversion

open PiCalculus

/-- GENERAL arbitrary-depth, arbitrary-context retyping, by all seven typing
constructors. Target ownership, ranks and every unfolded branch are derived. -/
theorem RankedType.retype {n : Nat} {Δ Ξ : Context} {p : Proc}
    (h : RankedType n Δ p) (he : ContextEquivalent Δ Ξ) : RankedType n Ξ p := by
  induction h generalizing Ξ with
  | nil hc hs => exact RankedType.nil (he.completed hc) (he.scope hs)
  | @outName n Δ e c b s p hg hc hh ha hb hp ih =>
    obtain ⟨c', u, hc', hu, hrk, hg', hm⟩ := he.lookup_head hg hc hh
    cases hm with
    | sendName hs =>
      exact RankedType.outName hg' hc' hu ha hb (ih (he.insert e ⟨hrk, hs⟩))
  | @inpName n Δ e c s p hg hc hh ha hp ih =>
    obtain ⟨c', u, hc', hu, hrk, hg', hm⟩ := he.lookup_head hg hc hh
    cases hm with
    | @recvName _ t hs =>
      exact RankedType.inpName hg' hc' hu ha
        (ih ((he.insert e (c := ⟨c.rank, s⟩) (d := ⟨c'.rank, t⟩) ⟨hrk, hs⟩).lift 0))
  | @outEndpoint n Δ e d c v k t s p hg hc hh hv hvt hne ha hb hp ih =>
    obtain ⟨c', u, hc', hu, hrk, hg', hm⟩ := he.lookup_head hg hc hh
    obtain ⟨v', hv', hrv⟩ := he.lookup hv
    cases hm with
    | @sendEndpoint _ _ _ t' _ s' ht hs =>
      have hpayload : (⟨k, t⟩ : Capability).Equivalent ⟨k, t'⟩ := ⟨rfl, ht⟩
      have hvnew := (hrv.symm.trans hvt).trans hpayload
      exact RankedType.outEndpoint hg' hc' hu hv' hvnew hne ha hb
        (ih ((he.erase d).insert e (c := ⟨c.rank, s⟩) (d := ⟨c'.rank, s'⟩) ⟨hrk, hs⟩))
  | @inpEndpoint n Δ e c r k t s p hg hc hh ha hp ih =>
    obtain ⟨c', u, hc', hu, hrk, hg', hm⟩ := he.lookup_head hg hc hh
    cases hm with
    | @recvEndpoint _ _ _ t' _ s' ht hs =>
      exact RankedType.inpEndpoint hg' hc' hu ha
        (ih (((he.insert e (c := ⟨c.rank, s⟩) (d := ⟨c'.rank, s'⟩) ⟨hrk, hs⟩).lift 0).insert
          ⟨.var 0, r⟩ (c := ⟨k, t⟩) (d := ⟨k, t'⟩) ⟨rfl, ht⟩))
  | par hd hp hq ihp ihq =>
    obtain ⟨Γ', Θ', hwhole, hd', hΓ, hΘ⟩ := he.split hd
    rw [hwhole]
    exact RankedType.par hd' (ihp hΓ) (ihq hΘ)
  | @nu n Δ c p hp ih =>
    exact RankedType.nu (c := c) (ih (he.bind (Capability.Equivalent.refl c)))

/-- Equivalence transports typing in BOTH directions at the same process/depth. -/
theorem RankedType.retype_iff {n : Nat} {Δ Ξ : Context} {p : Proc}
    (he : ContextEquivalent Δ Ξ) : RankedType n Δ p ↔ RankedType n Ξ p :=
  ⟨fun h => h.retype he, fun h => h.retype he.symm⟩


end Conversion
end Cslib.SessionTypes.Endpoint
