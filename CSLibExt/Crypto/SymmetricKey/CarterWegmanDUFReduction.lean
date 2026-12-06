/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Hash.UniversalHashingGameSemantics
public import CSLibExt.Crypto.SymmetricKey.CarterWegmanSecurity
-- The proof reuses the private Games 1 and 2 lemmas of the statistical bound.
import all CSLibExt.Crypto.SymmetricKey.CarterWegmanSecurity
import CSLibExt.Crypto.Framework.Averaging
import CSLibExt.Crypto.Hash.UniversalHashingGames

/-!
# The Carter–Wegman MAC bound with the difference adversary `B_H`

The Carter–Wegman MAC (Boneh and Shoup, Section 7.4, `CarterWegman.carterWegman`) tags a message
`m` under the key `(k₁, k₂)` with `(r, H(k₁, m) + F(k₂, r))` for a fresh uniform randomizer `r`.
This file proves Boneh and Shoup's Theorem 7.9 with the advantage `DUFadv[B_H, H]` of the
theorem's explicit difference adversary `B_H`, bound (7.24), for any keyed hash `H`. The
difference experiment is Attack Game 7.3 in the key-blind form `UniversalHashing.differenceGame`,
which lists the minuend first.

* `CarterWegman.dufTriple` and `CarterWegman.dufReduction`: the difference adversary `B_H` of the
  proof. It runs the forger and answers each tagging query with a fresh uniform pair
  `(rᵢ, vᵢ) ∈ R × T`, simulating the challenger of Game 2, whose answers do not depend on the hash
  key. When the forger outputs `(m, (r, v))`, it outputs the triple `(mⱼ, m, vⱼ - v)` for the
  first answered query `mⱼ` with `rⱼ = r` and `mⱼ ≠ m`, and a fixed default triple if there is
  none. With the minuend first, this triple wins exactly when `H(k₁, mⱼ) - H(k₁, m) = vⱼ - v`,
  equation (7.31).
* `CarterWegman.winProb_macStrongGame_carterWegman_randomFunction_le_differenceGame`: Games 1
  and 2 of the proof. Against the Carter–Wegman MAC built from a truly random function, a forger
  with any coins that makes at most `Q` tagging queries forges with probability at most
  `DUFadv[B_H, H] + Q² / (2 |R|) + 1 / |T|`.
* `CarterWegman.winProb_macStrongGame_carterWegman_le_differenceGame`: Theorem 7.9, bound (7.24),
  for a forger with uniform coins: `PRFadv[B_F, F] + DUFadv[B_H, H] + Q² / (2 |R|) + 1 / |T|`,
  with the PRF adversary `B_F = CarterWegman.prfReduction H Q A.forge`.
* `CarterWegman.isDifferenceUnpredictable_iff_forall_winProb_differenceGame_le`: the per-pair
  form of Definition 7.5 (`CarterWegman.IsDifferenceUnpredictable`) is the bound `ε` on every
  key-blind adversary's success in the difference experiment. So for an `ε`-DUF, `DUFadv[B_H, H]`
  is at most `ε`, and the bounds of `CSLibExt.Crypto.SymmetricKey.CarterWegmanSecurity` follow
  from the two bounds above whenever there are two distinct messages.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Section 6.1 (Attack Game 6.1) and Section 7.4 (Attack Game 7.3, Definition 7.5, Theorem 7.9 and
  its proof, equations (7.24)–(7.31)).
-/

@[expose] public section

namespace Cslib.Crypto.CarterWegman

open Cslib.Crypto.Framework
open Cslib.Crypto.UniversalHashing (differenceGame)
open Cslib.Probability.PMF (uniformOfFintype)

/-- **The output of the difference adversary `B_H`** (Boneh and Shoup, proof of Theorem 7.9). On
the forgery `(m, (r, v))` and the list of answered tagging queries `(mⱼ, (rⱼ, vⱼ))`, in order,
it is the triple `(mⱼ, m, vⱼ - v)` for the first entry with `rⱼ = r` and `mⱼ ≠ m`, the pair
`(mⱼ, m)` being an ordered pair of distinct messages. If there is no such entry, it is the
default triple `d`. -/
def dufTriple {M R T : Type*} [DecidableEq M] [DecidableEq R] [Sub T]
    (d : {p : M × M // p.1 ≠ p.2} × T) (out : M × (R × T)) (log : List (M × (R × T))) :
    {p : M × M // p.1 ≠ p.2} × T :=
  match h : log.find? (fun q => decide (q.2.1 = out.2.1 ∧ q.1 ≠ out.1)) with
  | some q => (⟨(q.1, out.1), (of_decide_eq_true (List.find?_some h :)).2⟩, q.2.2 - out.2.2)
  | none => d

/-- **The difference adversary `B_H`** (Boneh and Shoup, proof of Theorem 7.9). For a forger `A`
against a MAC with tags in `R × T` and a default triple `d`, `B_H` draws `A`'s coins and runs `A`,
answering each tagging query with a fresh uniform pair `(rᵢ, vᵢ) ∈ R × T`. On the forgery and the
list of answered queries it outputs `dufTriple d`. This is the law of its output, an adversary of
the key-blind difference experiment `UniversalHashing.differenceGame`; `B_H` uses no hash key. -/
noncomputable def dufReduction {M R T S : Type*} [DecidableEq M] [DecidableEq R] [Fintype R]
    [Nonempty R] [Fintype T] [AddCommGroup T] (A : MACForger M (R × T) S)
    (d : {p : M × M // p.1 ≠ p.2} × T) : PMF ({p : M × M // p.1 ≠ p.2} × T) :=
  A.coins.bind fun s =>
    (OracleComp.evalLog (fun _ => uniformOfFintype (R × T)) (A.forge s)).map fun p =>
      dufTriple d p.1 p.2

/-- Running on a tape mapped entrywise by `φ` is running with the encoder precomposed by `φ`. -/
private theorem duf_runTape_map {M C Rnd Rnd' α γ : Type*} (e : M → Rnd → C)
    (φ : Rnd' → Rnd) (d : γ) (k : α → γ) (c : OracleComp M C α) :
    ∀ (n : ℕ) (ρ : Fin n → Rnd'),
      OracleComp.runTape e d (fun a _ _ => k a) c n (fun i => φ (ρ i)) =
        OracleComp.runTape (fun m r => e m (φ r)) d (fun a _ _ => k a) c n ρ := by
  induction c with
  | pure a => intro n ρ; rfl
  | liftBind m k' ih =>
    intro n ρ
    cases n with
    | zero => rfl
    | succ n =>
      simp only [OracleComp.runTape]
      exact ih _ n (Fin.tail ρ)

/-- The hash `H` with one more key: the key `none` hashes every message to `0`. -/
private def dufHashZ {KH M T : Type*} [Zero T] (H : KH → M → T) : Option KH → M → T
  | none, _ => 0
  | some k, m => H k m

/-- `B_H`'s run on the tape `(ρᵢ, g ρᵢ)` is the Carter–Wegman run with the zero hash and `g`. -/
private theorem duf_run_tape_eq {KH M R T : Type*} [AddCommGroup T] (H : KH → M → T)
    (c : OracleComp M (R × T) (M × (R × T))) (Q : ℕ) (ρ : Fin Q → R) (g : R → T) :
    OracleComp.runTape (fun _ p => p) none (fun a _ _ => some a) (OracleComp.withLog [] c) Q
        (fun i => (ρ i, g (ρ i))) = runFullOpt (dufHashZ H) c Q none g ρ := by
  refine (duf_runTape_map (fun (_ : M) (p : R × T) => p) (fun r => (r, g r)) none
    (fun a => some a) _ Q ρ).trans ?_
  unfold runFullOpt
  apply OracleComp.runTape_congr
  intro m i
  simp [dufHashZ]

/-- On a transcript with distinct randomizers, `B_H` outputs the triple of the one answered
query at the forgery's randomizer, when its message differs from the forged one. -/
private theorem duf_dufTriple_eq {M R T : Type*} [DecidableEq M] [DecidableEq R] [Sub T]
    (d : {p : M × M // p.1 ≠ p.2} × T) (V : (M × (R × T)) × List (M × (R × T)))
    (hnodup : (logRands V.2).Nodup) (xj : M × (R × T)) (hxj : xj ∈ V.2)
    (hr : xj.2.1 = V.1.2.1) (hm : xj.1 ≠ V.1.1) :
    dufTriple d V.1 V.2 = (⟨(xj.1, V.1.1), hm⟩, xj.2.2 - V.1.2.2) := by
  have hfind : V.2.find? (fun q => decide (q.2.1 = V.1.2.1 ∧ q.1 ≠ V.1.1)) = some xj := by
    cases h : V.2.find? (fun q => decide (q.2.1 = V.1.2.1 ∧ q.1 ≠ V.1.1)) with
    | none =>
      rw [List.find?_eq_none] at h
      exact absurd (by simp [hr, hm]) (h xj hxj)
    | some y =>
      have hy := List.find?_some h
      have hymem := List.mem_of_find?_eq_some h
      simp only [decide_eq_true_eq] at hy
      exact congrArg some (List.inj_on_of_nodup_map hnodup hymem hxj (hy.1.trans hr.symm))
  unfold dufTriple
  split
  · next q hq =>
    rw [hfind] at hq
    cases hq
    rfl
  · next hq =>
    rw [hfind] at hq
    cases hq

open Classical in
/-- The difference game's check of `B_H`'s output on a run outcome, under the key `k1`. -/
private noncomputable def dufWin {KH M R T : Type*} [DecidableEq M] [DecidableEq R]
    [AddCommGroup T] (H : KH → M → T) (d : {p : M × M // p.1 ≠ p.2} × T) (k1 : KH)
    (o : Option ((M × (R × T)) × List (M × (R × T)))) : Bool :=
  decide (H k1 (o.elim d fun a => dufTriple d a.1 a.2).1.1.1 -
    H k1 (o.elim d fun a => dufTriple d a.1 a.2).1.1.2 = (o.elim d fun a => dufTriple d a.1 a.2).2)

/-- `B_H` wins on a reused randomizer whose hash difference is predicted. -/
private theorem duf_dufWin_some {KH M R T : Type*} [DecidableEq M] [DecidableEq R]
    [AddCommGroup T] (H : KH → M → T) (d : {p : M × M // p.1 ≠ p.2} × T) (k1 : KH)
    (V : (M × (R × T)) × List (M × (R × T))) (hnodup : (logRands V.2).Nodup)
    (xj : M × (R × T)) (hxj : xj ∈ V.2) (hr : xj.2.1 = V.1.2.1) (hm : xj.1 ≠ V.1.1)
    (hd : H k1 V.1.1 - H k1 xj.1 = V.1.2.2 - xj.2.2) : dufWin H d k1 (some V) = true := by
  classical
  unfold dufWin
  apply decide_eq_true
  simp only [Option.elim]
  rw [duf_dufTriple_eq d V hnodup xj hxj hr hm]
  change H k1 xj.1 - H k1 V.1.1 = xj.2.2 - V.1.2.2
  calc H k1 xj.1 - H k1 V.1.1 = -(H k1 V.1.1 - H k1 xj.1) := (neg_sub _ _).symm
    _ = -(V.1.2.2 - xj.2.2) := by rw [hd]
    _ = xj.2.2 - V.1.2.2 := neg_sub _ _

/-- Counting reused wins: for an injective tape and a fixed hash key, the functions on which the
forger wins with a reused randomizer are at most the functions on which `B_H` wins under that key
when it runs on the answers of the zero hash. -/
private theorem duf_card_reuse_le {KH M R T S : Type*} [Fintype R] [DecidableEq R] [Fintype T]
    [AddCommGroup T] [DecidableEq T] [DecidableEq M]
    (H : KH → M → T) (A : MACForger M (R × T) S) (Q : ℕ) (s : S) (ρ : Fin Q → R)
    (hinj : Function.Injective ρ) (d : {p : M × M // p.1 ≠ p.2} × T) (k1 : KH) :
    (Finset.univ.filter fun f : R → T => eReuse H A Q (k1, f, s, ρ) = true).card ≤
      (Finset.univ.filter fun g : R → T =>
        dufWin H d k1 (runFullOpt (dufHashZ H) (A.forge s) Q none g ρ) = true).card := by
  classical
  set A₁ := Finset.univ.filter fun f : R → T => eReuse H A Q (k1, f, s, ρ) = true with hA₁
  set B₁ := Finset.univ.filter fun g : R → T =>
    dufWin H d k1 (runFullOpt (dufHashZ H) (A.forge s) Q none g ρ) = true with hB₁
  set S₁ := Finset.univ.image fun f : R → T => runFullOpt H (A.forge s) Q k1 f ρ with hS₁
  have hsplitA := Finset.card_eq_sum_card_fiberwise
    (f := fun f : R → T => runFullOpt H (A.forge s) Q k1 f ρ) (s := A₁) (t := S₁)
    (fun f _ => Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ f)))
  have hsplitB := Finset.card_eq_sum_card_fiberwise
    (f := fun g : R → T => runFullOpt (dufHashZ H) (A.forge s) Q none g ρ)
    (s := B₁.filter fun g => runFullOpt (dufHashZ H) (A.forge s) Q none g ρ ∈ S₁) (t := S₁)
    (fun g hg => Finset.mem_coe.mpr (Finset.mem_filter.mp hg).2)
  have hfib : ∀ V ∈ S₁,
      (A₁.filter fun f => runFullOpt H (A.forge s) Q k1 f ρ = V).card ≤
        ((B₁.filter fun g => runFullOpt (dufHashZ H) (A.forge s) Q none g ρ ∈ S₁).filter
          fun g => runFullOpt (dufHashZ H) (A.forge s) Q none g ρ = V).card := by
    intro V hV
    obtain ⟨f₀, -, hf₀⟩ := Finset.mem_image.mp hV
    have hR : ((B₁.filter fun g => runFullOpt (dufHashZ H) (A.forge s) Q none g ρ ∈ S₁).filter
        fun g => runFullOpt (dufHashZ H) (A.forge s) Q none g ρ = V) =
        B₁.filter fun g => runFullOpt (dufHashZ H) (A.forge s) Q none g ρ = V := by
      ext g
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hg, -⟩, hgV⟩
        exact ⟨hg, hgV⟩
      · rintro ⟨hg, hgV⟩
        exact ⟨⟨hg, hgV ▸ hV⟩, hgV⟩
    rw [hR]
    cases V with
    | none =>
      have hempty : (A₁.filter fun f => runFullOpt H (A.forge s) Q k1 f ρ = none) = ∅ := by
        apply Finset.filter_false_of_mem
        intro f hf hnone
        obtain ⟨V'', hrun'', -⟩ := eReuse_true H A Q k1 f s ρ (Finset.mem_filter.mp hf).2
        rw [hnone] at hrun''
        cases hrun''
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    | some V' =>
      have hf₀' : runFullOpt (dufHashZ H) (A.forge s) Q (some k1) f₀ ρ = some V' := hf₀
      have hnodup : (logRands V'.2).Nodup :=
        nodup_logRands H k1 f₀ (A.forge s) [] Q ρ V' hf₀ hinj (by simp [logRands])
          (by simp [logRands])
      by_cases hgood : V'.1.2.1 ∈ logRands V'.2 ∧ V'.1 ∉ V'.2
      · obtain ⟨hreuse, hfreshpair⟩ := hgood
        obtain ⟨xj, hxjmem, hxjrand⟩ : ∃ xj ∈ V'.2, xj.2.1 = V'.1.2.1 := by
          simpa only [logRands, List.mem_map] using hreuse
        by_cases hd : H k1 V'.1.1 - H k1 xj.1 = V'.1.2.2 - xj.2.2
        · have hm : xj.1 ≠ V'.1.1 := by
            intro hmeq
            rw [hmeq, sub_self] at hd
            have hδ : V'.1.2.2 = xj.2.2 := (sub_eq_zero.mp hd.symm)
            have hpair : V'.1 = xj := Prod.ext hmeq.symm (Prod.ext hxjrand.symm hδ)
            exact hfreshpair (hpair ▸ hxjmem)
          calc (A₁.filter fun f => runFullOpt H (A.forge s) Q k1 f ρ = some V').card
              ≤ (Finset.univ.filter fun f =>
                  runFullOpt H (A.forge s) Q k1 f ρ = some V').card := by
                apply Finset.card_le_card
                intro f
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact fun h => h.2
            _ = (Finset.univ.filter (matchesLog (dufHashZ H) (some k1) V')).card := by
                congr 1
                ext f
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact runFullOpt_eq_some_iff_matches (dufHashZ H) A Q s ρ V' (some k1) f₀ hf₀'
                  (some k1) f
            _ = (Finset.univ.filter (matchesLog (dufHashZ H) none V')).card :=
                fiber_card_eq (dufHashZ H) V' hnodup (some k1) none
            _ = (B₁.filter fun g =>
                  runFullOpt (dufHashZ H) (A.forge s) Q none g ρ = some V').card := by
                congr 1
                ext g
                simp only [hB₁, Finset.mem_filter, Finset.mem_univ, true_and]
                rw [← runFullOpt_eq_some_iff_matches (dufHashZ H) A Q s ρ V' (some k1) f₀ hf₀'
                  none g]
                constructor
                · intro hg
                  refine ⟨?_, hg⟩
                  rw [hg]
                  exact duf_dufWin_some H d k1 V' hnodup xj hxjmem hxjrand hm hd
                · exact fun h => h.2
        · have hempty :
              (A₁.filter fun f => runFullOpt H (A.forge s) Q k1 f ρ = some V') = ∅ := by
            apply Finset.filter_false_of_mem
            intro f hf hrunV
            have hwin := (Finset.mem_filter.mp hf).2
            exact hd ((eReuse_iff_hdiff H A Q s ρ hinj V' hreuse hfreshpair xj hxjmem hxjrand
              k1 f hrunV).mp hwin)
          rw [hempty, Finset.card_empty]
          exact Nat.zero_le _
      · have hempty :
            (A₁.filter fun f => runFullOpt H (A.forge s) Q k1 f ρ = some V') = ∅ := by
          apply Finset.filter_false_of_mem
          intro f hf hrunV
          obtain ⟨V'', hrun'', -, hpair'', hmem''⟩ :=
            eReuse_true H A Q k1 f s ρ (Finset.mem_filter.mp hf).2
          have hVV : V' = V'' := Option.some_inj.mp (hrunV.symm.trans hrun'')
          rw [← hVV] at hpair'' hmem''
          exact hgood ⟨hmem'', hpair''⟩
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _
  calc A₁.card = ∑ V ∈ S₁, (A₁.filter fun f => runFullOpt H (A.forge s) Q k1 f ρ = V).card :=
        hsplitA
    _ ≤ ∑ V ∈ S₁,
          ((B₁.filter fun g => runFullOpt (dufHashZ H) (A.forge s) Q none g ρ ∈ S₁).filter
            fun g => runFullOpt (dufHashZ H) (A.forge s) Q none g ρ = V).card :=
        Finset.sum_le_sum hfib
    _ = (B₁.filter fun g => runFullOpt (dufHashZ H) (A.forge s) Q none g ρ ∈ S₁).card :=
        hsplitB.symm
    _ ≤ B₁.card := Finset.card_filter_le _ _

/-- Mapping a constant function gives a point mass. -/
private theorem duf_map_const {α β : Type*} (p : PMF α) (b : β) :
    p.map (fun _ => b) = PMF.pure b := by
  have heq : (fun _ : α => b) = Function.const α b := rfl
  rw [heq, PMF.map_const]

/-- For an injective tape `ρ`, reading a uniform function at the tape entries gives a uniform tape
of values. -/
private theorem duf_map_uniform_comp {R T : Type*} [Fintype R] [DecidableEq R] [Fintype T]
    [Nonempty T] {Q : ℕ} (ρ : Fin Q → R) (hinj : Function.Injective ρ) :
    (uniformOfFintype (R → T)).map (fun g i => g (ρ i)) = uniformOfFintype (Fin Q → T) := by
  classical
  let e : (R → T) ≃ (Fin Q → T) × ({r // r ∉ Set.range ρ} → T) :=
    (Equiv.piEquivPiSubtypeProd (fun r => r ∈ Set.range ρ) fun _ => T).trans
      (Equiv.prodCongr ((Equiv.ofInjective ρ hinj).symm.arrowCongr (Equiv.refl T))
        (Equiv.refl _))
  have he : (fun g : R → T => fun i => g (ρ i)) = Prod.fst ∘ e := by
    funext g i
    rfl
  rw [he, ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv,
    ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  have hc : ∀ a : Fin Q → T,
      (uniformOfFintype ({r // r ∉ Set.range ρ} → T)).map (fun _ => a) = PMF.pure a :=
    fun a => duf_map_const _ a
  simp only [hc, PMF.bind_pure]

/-- One branch of the reused-randomizer event is bounded by `B_H` on the same coins and
randomizers, with independent uniform tag values and an independent uniform hash key. -/
private theorem duf_branch_le {KH M R T S : Type*} [Fintype KH] [Nonempty KH] [Fintype R]
    [Nonempty R] [DecidableEq R] [Fintype T] [AddCommGroup T] [DecidableEq T] [DecidableEq M]
    (H : KH → M → T) (A : MACForger M (R × T) S) (Q : ℕ) (d : {p : M × M // p.1 ≠ p.2} × T)
    (s : S) (ρ : Fin Q → R) :
    winProb (branchPMF Q (eReuse H A Q) s ρ) ≤
      winProb ((uniformOfFintype KH).bind fun k1 => (uniformOfFintype (Fin Q → T)).map fun σ =>
        dufWin H d k1 (OracleComp.runTape (fun _ p => p) none (fun a _ _ => some a)
          (OracleComp.withLog [] (A.forge s)) Q (fun i => (ρ i, σ i)))) := by
  unfold branchPMF
  by_cases hinj : Function.Injective ρ
  · have h := winProb_bind_le (uniformOfFintype KH)
      (fun k1 => (uniformOfFintype (R → T)).map fun f => eReuse H A Q (k1, f, s, ρ))
      (fun k1 => (uniformOfFintype (Fin Q → T)).map fun σ =>
        dufWin H d k1 (OracleComp.runTape (fun _ p => p) none (fun a _ _ => some a)
          (OracleComp.withLog [] (A.forge s)) Q (fun i => (ρ i, σ i)))) le_rfl ?_
    · simpa using h
    intro k1 _
    rw [add_zero]
    calc winProb ((uniformOfFintype (R → T)).map fun f => eReuse H A Q (k1, f, s, ρ))
        ≤ winProb ((uniformOfFintype (R → T)).map fun g =>
            dufWin H d k1 (runFullOpt (dufHashZ H) (A.forge s) Q none g ρ)) := by
          rw [winProb_map_uniform, winProb_map_uniform]
          exact div_le_div_of_nonneg_right
            (Nat.cast_le.mpr (duf_card_reuse_le H A Q s ρ hinj d k1)) (Nat.cast_nonneg _)
      _ = winProb ((uniformOfFintype (Fin Q → T)).map fun σ =>
            dufWin H d k1 (OracleComp.runTape (fun _ p => p) none (fun a _ _ => some a)
              (OracleComp.withLog [] (A.forge s)) Q (fun i => (ρ i, σ i)))) := by
          rw [← duf_map_uniform_comp (T := T) ρ hinj, PMF.map_comp]
          congr 2
          funext g
          simp only [Function.comp_apply]
          rw [duf_run_tape_eq]
  · have hfalse : ∀ (k1 : KH) (f : R → T), eReuse H A Q (k1, f, s, ρ) = false := by
      intro k1 f
      simp [eReuse, badEv, hinj]
    simp only [hfalse, duf_map_const, PMF.bind_const, winProb_pure, Bool.false_eq_true,
      ite_false]
    exact winProb_nonneg _

open Classical in
/-- The difference experiment with the pair and target read off by projections. -/
private theorem duf_differenceGame_eq_bind {K M T : Type*} [Fintype K] [Nonempty K]
    [AddCommGroup T] (H : K → M → T) (μ : PMF ({p : M × M // p.1 ≠ p.2} × T)) :
    differenceGame H μ = μ.bind fun x => (uniformOfFintype K).map fun k =>
      decide (H k x.1.1.1 - H k x.1.1.2 = x.2) := by
  unfold differenceGame
  rfl

/-- A uniform tape of pairs is a uniform tape of first entries and an independent uniform tape of
second entries. -/
private theorem duf_uniform_tape_split {R T γ : Type*} [Fintype R] [Nonempty R] [Fintype T]
    [Nonempty T] (Q : ℕ) (F : (Fin Q → R × T) → PMF γ) :
    (uniformOfFintype (Fin Q → R × T)).bind F =
      (uniformOfFintype (Fin Q → R)).bind fun ρ =>
        (uniformOfFintype (Fin Q → T)).bind fun σ => F fun i => (ρ i, σ i) := by
  let e : ((Fin Q → R) × (Fin Q → T)) ≃ (Fin Q → R × T) :=
    { toFun := fun p i => (p.1 i, p.2 i)
      invFun := fun τ => (fun i => (τ i).1, fun i => (τ i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [uniformOfFintype_bind_bind, ← Cslib.Probability.PMF.uniformOfFintype_map_equiv e,
    PMF.bind_map]
  rfl

/-- Swapping two independent uniform samples. -/
private theorem duf_bind_map_swap {α β γ : Type*} [Fintype α] [Nonempty α] [Fintype β]
    [Nonempty β] (F : α → β → γ) :
    ((uniformOfFintype α).bind fun a => (uniformOfFintype β).map fun b => F a b) =
      (uniformOfFintype β).bind fun b => (uniformOfFintype α).map fun a => F a b := by
  simp only [← PMF.bind_pure_comp]
  exact PMF.bind_comm _ _ _

/-- `DUFadv[B_H, H]` as a game over the forger's coins, a uniform randomizer tape, a uniform hash
key and a uniform tape of tag values. -/
private theorem duf_differenceGame_dufReduction_eq {KH M R T S : Type*} [Fintype KH]
    [Nonempty KH] [Fintype R] [Nonempty R] [DecidableEq R] [Fintype T] [AddCommGroup T]
    [DecidableEq M] (H : KH → M → T) (Q : ℕ) (A : MACForger M (R × T) S)
    (hA : A.QueryBounded Q) (d : {p : M × M // p.1 ≠ p.2} × T) :
    differenceGame H (dufReduction A d) =
      A.coins.bind fun s => (uniformOfFintype (Fin Q → R)).bind fun ρ =>
        (uniformOfFintype KH).bind fun k1 => (uniformOfFintype (Fin Q → T)).map fun σ =>
          dufWin H d k1 (OracleComp.runTape (fun _ p => p) none (fun a _ _ => some a)
            (OracleComp.withLog [] (A.forge s)) Q (fun i => (ρ i, σ i))) := by
  rw [duf_differenceGame_eq_bind]
  unfold dufReduction
  rw [PMF.bind_bind]
  congr 1
  funext s
  have horacle : (fun _ : M => uniformOfFintype (R × T)) =
      fun x => (uniformOfFintype (R × T)).map ((fun (_ : M) (p : R × T) => p) x) := by
    funext x
    exact (PMF.map_id _).symm
  rw [horacle, OracleComp.map_evalLog_eq_runTape (fun (_ : M) (p : R × T) => p)
    (fun a => dufTriple d a.1 a.2) d (hA s), PMF.bind_map, duf_uniform_tape_split]
  congr 1
  funext ρ
  simp only [Function.comp_apply]
  rw [duf_bind_map_swap]
  congr 1
  funext k1
  congr 1
  funext σ
  have hc := OracleComp.comp_runTape (fun o => Option.elim o d fun a => dufTriple d a.1 a.2)
    (fun (_ : M) (p : R × T) => p) none (fun a _ _ => some a)
    (OracleComp.withLog [] (A.forge s)) Q (fun i => (ρ i, σ i))
  simp only [Option.elim_none, Option.elim_some] at hc
  unfold dufWin
  rw [hc]

/-- **Games 1 and 2 of the proof of Theorem 7.9, with `B_H`** (Boneh and Shoup, Section 7.4,
equations (7.27)–(7.31)). Let `H` be a keyed hash with a finite nonempty key type into a finite
abelian group `T`, and let `R` be a finite nonempty randomizer type. Against the Carter–Wegman MAC
built from a truly random function `f : R → T`, which is uniform and serves as its own key, every
forger `A` that makes at most `Q` tagging queries, with any coins, outputs a strong forgery
(Attack Game 6.1) with probability at most `DUFadv[B_H, H] + Q² / (2 |R|) + 1 / |T|`. Here
`DUFadv[B_H, H]` is the probability that `B_H = dufReduction A d` wins the difference experiment
against `H`, for any default triple `d`. -/
theorem winProb_macStrongGame_carterWegman_randomFunction_le_differenceGame
    {KH M R T S : Type*} [Fintype KH] [Nonempty KH] [Fintype R] [Nonempty R] [DecidableEq R]
    [Fintype T] [AddCommGroup T] [DecidableEq T] [DecidableEq M] (H : KH → M → T) (Q : ℕ)
    (A : MACForger M (R × T) S) (hA : A.QueryBounded Q) (d : {p : M × M // p.1 ≠ p.2} × T) :
    winProb (macStrongGame (carterWegman H fun f : R → T => f) A) ≤
      winProb (differenceGame H (dufReduction A d)) +
        (Q : ℝ) ^ 2 / (2 * Fintype.card R) + 1 / Fintype.card T := by
  rw [macStrongGame_carterWegman_randomFunction_eq_map_winEv H Q A hA]
  have hsplit := split3 H A Q
  obtain ⟨sf, ρf, hfresh⟩ := exists_winProb_le_branchPMF A.coins Q (eFresh H A Q)
  have hreuse : winProb ((jointPMF A.coins Q).map (eReuse H A Q)) ≤
      winProb (differenceGame H (dufReduction A d)) := by
    rw [map_jointPMF_eq_bind_branchPMF, duf_differenceGame_dufReduction_eq H Q A hA d]
    have h1 := winProb_bind_le A.coins _ _ le_rfl fun s _ =>
      (winProb_bind_le (uniformOfFintype (Fin Q → R)) _ _ le_rfl fun ρ _ =>
        (duf_branch_le H A Q d s ρ).trans (le_add_of_nonneg_right le_rfl))
    simpa using h1
  linarith [hsplit, hfresh.trans (winProb_branchPMF_eFresh_le H A Q sf ρf), hreuse,
    winProb_map_badEv_le (KH := KH) (R := R) (T := T) A.coins Q]

/-- **Security of the Carter–Wegman MAC** (Boneh and Shoup, Theorem 7.9, bound (7.24)). Let `H` be
a keyed hash with a finite nonempty key type into a finite abelian group `T`, let `F` be a keyed
function with a finite nonempty key type from a finite nonempty randomizer type `R` to `T`, and let
`A` be a forger with uniform coins on a finite nonempty type that makes at most `Q` tagging
queries. Then `A` outputs a strong forgery against the Carter–Wegman MAC built from `H` and `F`
(Attack Game 6.1) with probability at most `PRFadv[B_F, F] + DUFadv[B_H, H] + Q² / (2 |R|) +
1 / |T|`, for the PRF adversary `B_F = prfReduction H Q A.forge` and the difference adversary
`B_H = dufReduction A d`, with any default triple `d`. -/
theorem winProb_macStrongGame_carterWegman_le_differenceGame {KH KF M R T S : Type*}
    [Fintype KH] [Nonempty KH] [Fintype KF] [Nonempty KF] [Fintype R] [Nonempty R]
    [DecidableEq R] [Fintype T] [AddCommGroup T] [DecidableEq T] [DecidableEq M] [Fintype S]
    [Nonempty S] (H : KH → M → T) (F : KF → R → T) (Q : ℕ) (A : MACForger M (R × T) S)
    (hcoins : A.coins = uniformOfFintype S) (hA : A.QueryBounded Q)
    (d : {p : M × M // p.1 ≠ p.2} × T) :
    winProb (macStrongGame (carterWegman H F) A) ≤
      Cslib.Crypto.PRF.prfAdvantage F (prfReduction H Q A.forge) +
        winProb (differenceGame H (dufReduction A d)) +
        (Q : ℝ) ^ 2 / (2 * Fintype.card R) + 1 / Fintype.card T := by
  have hAdv := advantage_macStrongGame_carterWegman_eq_prfAdvantage H F Q A hcoins hA
  have h1 := winProb_macStrongGame_carterWegman_randomFunction_le_differenceGame H Q A hA d
  simp only [advantage] at hAdv
  linarith [(abs_le.mp (le_of_eq hAdv)).2]

/-- **The per-pair and adversary forms of Definition 7.5 agree** (Boneh and Shoup, Attack Game 7.3
and Definition 7.5). For a keyed hash with a finite nonempty key type into an abelian group, `H` is
an `ε`-DUF in the per-pair form `IsDifferenceUnpredictable` iff `0 ≤ ε` and every key-blind
adversary, given by the law `μ` of its output, wins the difference experiment with probability at
most `ε`. -/
theorem isDifferenceUnpredictable_iff_forall_winProb_differenceGame_le {KH M T : Type*}
    [Fintype KH] [Nonempty KH] [AddCommGroup T] (H : KH → M → T) (ε : ℝ) :
    IsDifferenceUnpredictable H ε ↔
      0 ≤ ε ∧ ∀ μ : PMF ({p : M × M // p.1 ≠ p.2} × T), winProb (differenceGame H μ) ≤ ε := by
  constructor
  · rintro ⟨-, hε, h⟩
    refine ⟨hε, (Cslib.Crypto.UniversalHashing.difference_universal_iff_differenceGame H hε).mp
      fun p δ => ?_⟩
    exact h p.1.2 p.1.1 (Ne.symm p.2) δ
  · rintro ⟨hε, h⟩
    refine ⟨inferInstance, hε, fun m₀ m₁ hne δ => ?_⟩
    exact (Cslib.Crypto.UniversalHashing.difference_universal_iff_differenceGame H hε).mpr h
      ⟨(m₁, m₀), Ne.symm hne⟩ δ

end Cslib.Crypto.CarterWegman
