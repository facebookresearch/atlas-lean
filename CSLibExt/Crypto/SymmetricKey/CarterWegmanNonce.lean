/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.CarterWegmanDUFReduction

import CSLibExt.Crypto.Framework.Averaging

/-!
# The nonce-based Carter–Wegman MAC

The nonce-based Carter–Wegman MAC (Boneh and Shoup, Section 7.5) tags a message `m` with a nonce
`ν` under the key `(k₁, k₂)` by `H(k₁, m) + F(k₂, ν)`, for a keyed hash `H` and a keyed function
`F` into an abelian group `T`, and accepts a tag for `(m, ν)` when it equals that value. The
signer must never use a nonce twice. This file proves Boneh and Shoup's Theorem 7.10, the
nonce-based analogue of Theorem 7.9, whose bound has no randomizer-collision term.

* `CarterWegman.nonceCarterWegman H F`: the MAC, as the deterministic MAC
  `Framework.Migration.prfMac` on message–nonce pairs. Attack Game 7.4 is then the strong forgery
  experiment `Framework.macStrongGame` on those pairs: a forgery `((m, ν), t)` wins when it
  verifies and is not a tagged pair with its tag, and it may use a nonce of a tagging query.
* `Framework.MACForger.NonceRespecting`: the rule of Attack Game 7.4 that the forger never asks
  for a tag with a nonce it used before, whatever tags it receives.
* `CarterWegman.noncePrfReduction`: the PRF adversary `B_F`. For a forger with uniform coins, the
  strong forgery experiment is the real world of `B_F`
  (`CarterWegman.macStrongGame_nonceCarterWegman_eq_prfReal`), and replacing `F` by a truly random
  function `N → T` changes the forgery probability by exactly `PRFadv[B_F, F]`
  (`CarterWegman.advantage_macStrongGame_nonceCarterWegman_eq_prfAdvantage`).
* `CarterWegman.nonceDufReduction`: the difference adversary `B_H`. It runs the forger, answers
  each tagging query with a fresh uniform tag, and outputs `CarterWegman.dufTriple` of the run.
  Against the MAC built from a truly random function, a nonce-respecting forger with any coins
  forges with probability at most `DUFadv[B_H, H] + 1 / |T|`
  (`CarterWegman.winProb_macStrongGame_nonceCarterWegman_randomFunction_le_differenceGame`).
* `CarterWegman.winProb_macStrongGame_nonceCarterWegman_le_differenceGame`: Theorem 7.10,
  `PRFadv[B_F, F] + DUFadv[B_H, H] + 1 / |T|` for a nonce-respecting forger with uniform coins.
* `IsDifferenceUnpredictable.winProb_macStrongGame_nonceCarterWegman_randomFunction_le` and
  `IsDifferenceUnpredictable.winProb_macStrongGame_nonceCarterWegman_le`: the same two bounds
  with `ε` in place of `DUFadv[B_H, H]` for an `ε`-DUF in the per-pair form of Definition 7.5.

No query budget is assumed.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Section 7.4 (Attack Game 7.3, Definition 7.5 and Theorem 7.9 with its proof) and Section 7.5
  (nonce-based MACs, Attack Game 7.4, the nonce-based Carter–Wegman MAC and Theorem 7.10).
-/

@[expose] public section

namespace Cslib.Crypto.Framework

/-- **Nonce-respecting forger** (Boneh and Shoup, Attack Game 7.4, which requires `Nᵢ ≠ Nⱼ` for
all `j < i`). A forger against a MAC on message–nonce pairs is nonce-respecting when, for all of
its coins and every deterministic tagging oracle `O`, the nonces of its queries, in order, are
distinct. This restricts forgers; no oracle rejects a query. It quantifies over every tagging
oracle rather than over the runs of one scheme, because the proof of Theorem 7.10 runs the same
forger against a truly random function. -/
def MACForger.NonceRespecting {M N T S : Type*} (A : MACForger (M × N) T S) : Prop :=
  ∀ (s : S) (O : M × N → T), (((A.forge s).queries O).map Prod.snd).Nodup

end Cslib.Crypto.Framework

namespace Cslib.Crypto.CarterWegman

open Cslib.Crypto.Framework
open Cslib.Crypto.UniversalHashing (differenceGame)
open Cslib.Probability.PMF (uniformOfFintype)

/-- **The nonce-based Carter–Wegman MAC** (Boneh and Shoup, Section 7.5). For a keyed hash `H` and
a keyed function `F` with values in `T`, the key is a uniform pair `(k₁, k₂)`, the tag of a
message `m` with nonce `ν` is `H(k₁, m) + F(k₂, ν)`, and a tag verifies for `(m, ν)` when it
equals that value. It is the deterministic MAC `Framework.Migration.prfMac` on message–nonce
pairs, so a tagging query and a forgery carry their nonce: the strong forgery `((m, ν), t)` is
the book's forgery triple `(m, t, ν)`. -/
noncomputable def nonceCarterWegman {KH KF M N T : Type*} [Fintype KH] [Nonempty KH]
    [Fintype KF] [Nonempty KF] [DecidableEq M] [DecidableEq N] [Add T] [DecidableEq T]
    (H : KH → M → T) (F : KF → N → T) : MACScheme (M × N) (KH × KF) T :=
  Migration.prfMac fun k x => H k.1 x.1 + F k.2 x.2

/-- **A forger run through a PRF oracle** (Boneh and Shoup, proof of Theorem 7.10). For a hash key
`k₁` and a list `log` of tagged message–nonce pairs, it runs the forger and answers a tagging
query `(m, ν)` by querying its oracle `O : N → T` at `ν` and returning `H(k₁, m) + O(ν)`,
adding the tagged pair to the front of `log`. When the forger outputs `((m, ν), t)`, it queries
`O` at `ν` and outputs `true` exactly when `t = H(k₁, m) + O(ν)` and `((m, ν), t)` is not in
`log`. -/
def nonceMacReduction {KH M N T : Type*} [DecidableEq M] [DecidableEq N] [Add T]
    [DecidableEq T] (H : KH → M → T) (k₁ : KH) (log : List ((M × N) × T)) :
    OracleComp (M × N) T ((M × N) × T) → OracleComp N T Bool
  | .pure p => .liftBind p.1.2 fun y => .pure (decide (p.2 = H k₁ p.1.1 + y ∧ p ∉ log))
  | .liftBind x k => .liftBind x.2 fun y =>
      nonceMacReduction H k₁ ((x, H k₁ x.1 + y) :: log) (k (H k₁ x.1 + y))

/-- **The PRF adversary `B_F`** (Boneh and Shoup, proof of Theorem 7.10). With coins `(k₁, s)`, a
hash key and the forger's coins, and oracle access to a function `O : N → T`, it runs `forge s`
through `nonceMacReduction` from the empty log: it answers each tagging query `(m, ν)` with
`H(k₁, m) + O(ν)` and checks the forgery with one more query. It samples no randomizers, as the
forger supplies the nonces. -/
def noncePrfReduction {KH M N T S : Type*} [DecidableEq M] [DecidableEq N] [Add T]
    [DecidableEq T] (H : KH → M → T) (forge : S → OracleComp (M × N) T ((M × N) × T))
    (ω : KH × S) : OracleComp N T Bool :=
  nonceMacReduction H ω.1 [] (forge ω.2)

/-- The deterministic win of a forger run against the tag function `G k`. -/
private def pnwin {K M N T : Type*} [DecidableEq M] [DecidableEq N] [DecidableEq T]
    (G : K → M × N → T) (k : K) (c : OracleComp (M × N) T ((M × N) × T)) : Bool :=
  decide ((c.run (G k)).2 = G k (c.run (G k)).1) &&
    decide (c.run (G k) ∉ (c.queries (G k)).map fun x => (x, G k x))

/-- The strong forgery experiment of a deterministic MAC on message-nonce pairs. -/
private theorem p_macStrongGame_prfMac_eq {K M N T S : Type*} [Fintype K] [Nonempty K]
    [DecidableEq M] [DecidableEq N] [DecidableEq T] (G : K → M × N → T)
    (A : MACForger (M × N) T S) :
    macStrongGame (Migration.prfMac G) A =
      (uniformOfFintype K).bind fun k => A.coins.bind fun s =>
        PMF.pure (pnwin G k (A.forge s)) := by
  simp only [macStrongGame, Migration.prfMac, EncryptThenMac.detMac_gen,
    EncryptThenMac.detMac_tag, EncryptThenMac.detMac_verify, OracleComp.evalLog_pure_comp,
    PMF.pure_map, pnwin]

/-- The run of `nonceMacReduction`. -/
private theorem p_run_nonceMacReduction {KH M N T : Type*} [DecidableEq M] [DecidableEq N] [Add T]
    [DecidableEq T] (H : KH → M → T) (k₁ : KH) (O : N → T) :
    ∀ (log : List ((M × N) × T)) (c : OracleComp (M × N) T ((M × N) × T)),
      (nonceMacReduction H k₁ log c).run O =
        decide ((c.run fun x => H k₁ x.1 + O x.2).2 =
            H k₁ (c.run fun x => H k₁ x.1 + O x.2).1.1 +
              O (c.run fun x => H k₁ x.1 + O x.2).1.2 ∧
          c.run (fun x => H k₁ x.1 + O x.2) ∉
            ((c.queries fun x => H k₁ x.1 + O x.2).map fun x => (x, H k₁ x.1 + O x.2)) ++ log)
  | log, .pure p => by
    simp only [nonceMacReduction, OracleComp.run, OracleComp.queries, List.map_nil,
      List.nil_append]
  | log, .liftBind x k => by
    rw [nonceMacReduction, OracleComp.run, p_run_nonceMacReduction H k₁ O _ (k _)]
    simp only [OracleComp.run, OracleComp.queries, List.map_cons, List.mem_append,
      List.mem_cons]
    exact decide_eq_decide.mpr (by tauto)

/-- A computation that never repeats a nonce gives the same to every continuation, which also
never asks the first nonce again. -/
private theorem p_nr_cont {M N T α : Type*} {x : M × N}
    {k : T → OracleComp (M × N) T α}
    (h : ∀ O : M × N → T,
      ((OracleComp.queries O (.liftBind x k : OracleComp (M × N) T α)).map Prod.snd).Nodup)
    (y : T) :
    (∀ O : M × N → T, ((OracleComp.queries O (k y)).map Prod.snd).Nodup) ∧
      ∀ O : M × N → T, x.2 ∉ (OracleComp.queries O (k y)).map Prod.snd := by
  classical
  have key : ∀ O : M × N → T,
      x.2 ∉ (OracleComp.queries (Function.update O x y) (k y)).map Prod.snd ∧
        ((OracleComp.queries (Function.update O x y) (k y)).map Prod.snd).Nodup := by
    intro O
    have h1 := h (Function.update O x y)
    simpa only [OracleComp.queries, Function.update_self, List.map_cons, List.nodup_cons]
      using h1
  have heq : ∀ O : M × N → T,
      OracleComp.queries (Function.update O x y) (k y) = OracleComp.queries O (k y) := by
    intro O
    refine (OracleComp.run_congr (k y) fun z hz => ?_).2
    rw [Function.update_of_ne]
    rintro rfl
    exact (key O).1 (List.mem_map_of_mem hz)
  refine ⟨fun O => ?_, fun O => ?_⟩
  · rw [← heq O]
    exact (key O).2
  · rw [← heq O]
    exact (key O).1

/-- A uniform function splits at a point into its value there, uniform, and the rest. -/
private theorem p_map_uniform_update {N T β : Type*} [Fintype N] [DecidableEq N] [Fintype T]
    [Nonempty T] (ν : N) (Φ : T → (N → T) → β)
    (hΦ : ∀ y g z, Φ y (Function.update g ν z) = Φ y g) :
    (uniformOfFintype (N → T)).map (fun g => Φ (g ν) g) =
      (uniformOfFintype T).bind fun y => (uniformOfFintype (N → T)).map (Φ y) := by
  let e := Equiv.funSplitAt ν T
  have hU : uniformOfFintype (N → T) =
      (uniformOfFintype (T × ({j // j ≠ ν} → T))).map e.symm :=
    (Cslib.Probability.PMF.uniformOfFintype_map_equiv e.symm).symm
  have h1 : ∀ p : T × ({j // j ≠ ν} → T), e.symm p ν = p.1 := by
    intro p
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  have h2 : ∀ (y z : T) (r : {j // j ≠ ν} → T),
      e.symm (z, r) = Function.update (e.symm (y, r)) ν z := by
    intro y z r
    funext j
    by_cases hj : j = ν
    · subst hj
      simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hj]
  have hL : (uniformOfFintype (N → T)).map (fun g => Φ (g ν) g) =
      (uniformOfFintype T).bind fun y =>
        (uniformOfFintype ({j // j ≠ ν} → T)).map fun r => Φ y (e.symm (y, r)) := by
    rw [hU, PMF.map_comp, ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
    congr 1
    funext y
    rw [PMF.map_comp]
    congr 1
    funext r
    simp only [Function.comp_apply, h1]
  have hR : ∀ y, (uniformOfFintype (N → T)).map (Φ y) =
      (uniformOfFintype ({j // j ≠ ν} → T)).map fun r => Φ y (e.symm (y, r)) := by
    intro y
    rw [hU, PMF.map_comp, ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
    have hz : ∀ z : T, (PMF.map (fun b => (z, b)) (uniformOfFintype ({j // j ≠ ν} → T))).map
        (Φ y ∘ e.symm) = (uniformOfFintype ({j // j ≠ ν} → T)).map
          (fun r => Φ y (e.symm (y, r))) := by
      intro z
      rw [PMF.map_comp]
      congr 1
      funext r
      simp only [Function.comp_apply]
      rw [h2 y z r, hΦ]
    simp only [hz, PMF.bind_const]
  rw [hL]
  congr 1
  funext y
  rw [hR y]

/-- **Lazy sampling for nonce-respecting computations**: answering each query `(m, ν)` with
`g ν` for a uniform function `g` is answering with fresh uniform values. -/
private theorem p_lazy {M N T α : Type*} [Fintype N] [DecidableEq N] [Fintype T] [Nonempty T] :
    ∀ (c : OracleComp (M × N) T α), (∀ O : M × N → T, ((c.queries O).map Prod.snd).Nodup) →
      (uniformOfFintype (N → T)).map (fun g => (c.run (fun x => g x.2),
          (c.queries (fun x => g x.2)).map fun x => (x, g x.2))) =
        OracleComp.evalLog (fun _ => uniformOfFintype T) c
  | .pure a, _ => by
    simp only [OracleComp.run, OracleComp.queries, List.map_nil, OracleComp.evalLog_pure]
    exact PMF.map_const _ _
  | .liftBind x k, h => by
    have hk := p_nr_cont h
    rw [OracleComp.evalLog_liftBind]
    let Φ : T → (N → T) → α × List ((M × N) × T) := fun y g =>
      (OracleComp.run (fun z => g z.2) (k y),
        (x, y) :: (OracleComp.queries (fun z => g z.2) (k y)).map fun z => (z, g z.2))
    have hΦ : ∀ y g w, Φ y (Function.update g x.2 w) = Φ y g := by
      intro y g w
      have hne : ∀ z ∈ OracleComp.queries (fun z => Function.update g x.2 w z.2) (k y),
          z.2 ≠ x.2 := by
        intro z hz hzx
        have hmem : z.2 ∈ (OracleComp.queries (fun z => Function.update g x.2 w z.2) (k y)).map
            Prod.snd := List.mem_map_of_mem (f := Prod.snd) hz
        rw [hzx] at hmem
        exact (hk y).2 _ hmem
      have hrc := OracleComp.run_congr (k y) (O := fun z => Function.update g x.2 w z.2)
        (O' := fun z => g z.2) fun z hz => Function.update_of_ne (hne z hz) _ _
      simp only [Φ, hrc.1, hrc.2]
      congr 2
      refine List.map_congr_left fun z hz => ?_
      rw [← hrc.2] at hz
      rw [Function.update_of_ne (hne z hz)]
    have hlhs : (fun g : N → T =>
        (OracleComp.run (fun x => g x.2) (.liftBind x k : OracleComp (M × N) T α),
          (OracleComp.queries (fun x => g x.2) (.liftBind x k : OracleComp (M × N) T α)).map
            fun x => (x, g x.2))) = fun g => Φ (g x.2) g := by
      funext g
      simp only [OracleComp.run, OracleComp.queries, List.map_cons, Φ]
    rw [hlhs, p_map_uniform_update x.2 Φ hΦ]
    congr 1
    funext y
    rw [← p_lazy (k y) (hk y).1, PMF.map_comp]
    rfl

/-- In a list of message-nonce pairs with distinct nonces, the first pair with the nonce of a
member is that member. -/
private theorem p_find_nonce {M N : Type*} [DecidableEq N] :
    ∀ (l : List (M × N)), (l.map Prod.snd).Nodup → ∀ x ∈ l,
      l.find? (fun y => decide (y.2 = x.2)) = some x
  | [], _, x, hx => absurd hx (List.not_mem_nil)
  | y :: l, h, x, hx => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp
    · have hne : y.2 ≠ x.2 := fun he => h.1 (he ▸ List.mem_map_of_mem (f := Prod.snd) hx')
      simp only [List.find?_cons, hne, decide_false]
      exact p_find_nonce l h.2 x hx'

/-- The hash of the message queried with the nonce `ν`, or `0`. -/
private def pshift {KH M N T : Type*} [DecidableEq N] [Zero T] (H : KH → M → T) (k₁ : KH)
    (qs : List (M × N)) (ν : N) : T :=
  match qs.find? (fun y => decide (y.2 = ν)) with
  | some y => H k₁ y.1
  | none => 0

/-- The change of variables: add the hash of the message queried with each nonce. -/
private def pPsi {KH M N T α : Type*} [DecidableEq N] [AddCommGroup T] (H : KH → M → T) (k₁ : KH)
    (c : OracleComp (M × N) T α) (f : N → T) : N → T :=
  fun ν => f ν + pshift H k₁ (OracleComp.queries (fun x => H k₁ x.1 + f x.2) c) ν

/-- The change of variables keeps the run: at each queried nonce it adds the hash of that
query's message. -/
private theorem p_psi_run {KH M N T α : Type*} [DecidableEq N] [AddCommGroup T] (H : KH → M → T)
    (k₁ : KH) (c : OracleComp (M × N) T α)
    (hc : ∀ O : M × N → T, ((OracleComp.queries O c).map Prod.snd).Nodup) (f : N → T) :
    OracleComp.run (fun x => H k₁ x.1 + f x.2) c =
        OracleComp.run (fun x => pPsi H k₁ c f x.2) c ∧
      OracleComp.queries (fun x => H k₁ x.1 + f x.2) c =
        OracleComp.queries (fun x => pPsi H k₁ c f x.2) c ∧
      ∀ x ∈ OracleComp.queries (fun x => H k₁ x.1 + f x.2) c,
        pPsi H k₁ c f x.2 = H k₁ x.1 + f x.2 := by
  have hpt : ∀ x ∈ OracleComp.queries (fun x => H k₁ x.1 + f x.2) c,
      pPsi H k₁ c f x.2 = H k₁ x.1 + f x.2 := by
    intro x hx
    simp only [pPsi, pshift, p_find_nonce _ (hc _) x hx]
    exact add_comm _ _
  have hrc := OracleComp.run_congr c (O := fun x => H k₁ x.1 + f x.2)
    (O' := fun x => pPsi H k₁ c f x.2) fun x hx => (hpt x hx).symm
  exact ⟨hrc.1, hrc.2, hpt⟩

/-- The change of variables is injective on functions. -/
private theorem p_psi_inj {KH M N T α : Type*} [DecidableEq N] [AddCommGroup T] (H : KH → M → T)
    (k₁ : KH) (c : OracleComp (M × N) T α)
    (hc : ∀ O : M × N → T, ((OracleComp.queries O c).map Prod.snd).Nodup) :
    Function.Injective (pPsi H k₁ c) := by
  intro f f' hff
  have h1 := (p_psi_run H k₁ c hc f).2.1
  have h2 := (p_psi_run H k₁ c hc f').2.1
  have hq : OracleComp.queries (fun x => H k₁ x.1 + f x.2) c =
      OracleComp.queries (fun x => H k₁ x.1 + f' x.2) c := by
    rw [h1, h2, hff]
  funext ν
  have h := congrFun hff ν
  simp only [pPsi, hq] at h
  exact add_right_cancel h

/-- `B_H`'s output on a run whose forged nonce is that of a query of another message. -/
private theorem p_dufTriple_eq {M N T : Type*} [DecidableEq M] [DecidableEq N] [Sub T]
    (d : {p : M × M // p.1 ≠ p.2} × T) (out : (M × N) × T) (qs : List (M × N))
    (O : M × N → T) (hqs : (qs.map Prod.snd).Nodup) (xj : M × N) (hxj : xj ∈ qs)
    (hn : xj.2 = out.1.2) (hm : xj.1 ≠ out.1.1) :
    dufTriple d (out.1.1, (out.1.2, out.2))
        ((qs.map fun x => (x, O x)).map fun q => (q.1.1, (q.1.2, q.2))) =
      (⟨(xj.1, out.1.1), hm⟩, O xj - out.2) := by
  have hfind : ((qs.map fun x => (x, O x)).map fun q => (q.1.1, (q.1.2, q.2))).find?
      (fun q => decide (q.2.1 = out.1.2 ∧ q.1 ≠ out.1.1)) = some (xj.1, (xj.2, O xj)) := by
    cases h : ((qs.map fun x => (x, O x)).map fun q => (q.1.1, (q.1.2, q.2))).find?
        (fun q => decide (q.2.1 = out.1.2 ∧ q.1 ≠ out.1.1)) with
    | none =>
      rw [List.find?_eq_none] at h
      have hmem : (xj.1, (xj.2, O xj)) ∈
          ((qs.map fun x => (x, O x)).map fun q => (q.1.1, (q.1.2, q.2))) := by
        simp only [List.map_map, List.mem_map, Function.comp_apply]
        exact ⟨xj, hxj, rfl⟩
      exact absurd (by simp [hn, hm]) (h _ hmem)
    | some y =>
      have hy := List.find?_some h
      have hymem := List.mem_of_find?_eq_some h
      simp only [decide_eq_true_eq] at hy
      simp only [List.map_map, List.mem_map, Function.comp_apply] at hymem
      obtain ⟨z, hz, rfl⟩ := hymem
      have hzx : z = xj := List.inj_on_of_nodup_map hqs hz hxj (hy.1.trans hn.symm)
      subst hzx
      rfl
  unfold dufTriple
  split
  · next q hq =>
    rw [hfind] at hq
    cases hq
    rfl
  · next hq =>
    rw [hfind] at hq
    cases hq

/-- `B_H`'s output on the lazy run with the answers `g ν`. -/
private def ptrip {M N T : Type*} [DecidableEq M] [DecidableEq N] [Sub T]
    (d : {p : M × M // p.1 ≠ p.2} × T) (c : OracleComp (M × N) T ((M × N) × T)) (g : N → T) :
    {p : M × M // p.1 ≠ p.2} × T :=
  dufTriple d ((OracleComp.run (fun x => g x.2) c).1.1,
      ((OracleComp.run (fun x => g x.2) c).1.2, (OracleComp.run (fun x => g x.2) c).2))
    (((OracleComp.queries (fun x => g x.2) c).map fun x => (x, g x.2)).map
      fun q => (q.1.1, (q.1.2, q.2)))

/-- The win against the random-function MAC, as a proposition. -/
private theorem p_pnwin_iff {KH M N T : Type*} [DecidableEq M] [DecidableEq N] [Add T]
    [DecidableEq T]
    (H : KH → M → T) (k₁ : KH) (f : N → T) (c : OracleComp (M × N) T ((M × N) × T)) :
    pnwin (fun (k : KH × (N → T)) (x : M × N) => H k.1 x.1 + k.2 x.2) (k₁, f) c = true ↔
      (OracleComp.run (fun x => H k₁ x.1 + f x.2) c).2 =
          H k₁ (OracleComp.run (fun x => H k₁ x.1 + f x.2) c).1.1 +
            f (OracleComp.run (fun x => H k₁ x.1 + f x.2) c).1.2 ∧
        OracleComp.run (fun x => H k₁ x.1 + f x.2) c ∉
          (OracleComp.queries (fun x => H k₁ x.1 + f x.2) c).map
            fun x => (x, H k₁ x.1 + f x.2) := by
  simp only [pnwin, Bool.and_eq_true, decide_eq_true_eq]

/-- Wins at a nonce of a query: at most the functions on which `B_H` wins under `k₁`. -/
private theorem p_card_reuse_le {KH M N T : Type*} [Fintype N] [DecidableEq N] [Fintype T]
    [AddCommGroup T] [DecidableEq T] [DecidableEq M] (H : KH → M → T)
    (d : {p : M × M // p.1 ≠ p.2} × T) (c : OracleComp (M × N) T ((M × N) × T))
    (hc : ∀ O : M × N → T, ((OracleComp.queries O c).map Prod.snd).Nodup) (k₁ : KH) :
    (Finset.univ.filter fun f : N → T =>
        pnwin (fun (k : KH × (N → T)) (x : M × N) => H k.1 x.1 + k.2 x.2) (k₁, f) c = true ∧
          (OracleComp.run (fun x => H k₁ x.1 + f x.2) c).1.2 ∈
            (OracleComp.queries (fun x => H k₁ x.1 + f x.2) c).map Prod.snd).card ≤
      (Finset.univ.filter fun g : N → T =>
        H k₁ (ptrip d c g).1.1.1 - H k₁ (ptrip d c g).1.1.2 = (ptrip d c g).2).card := by
  refine Finset.card_le_card_of_injOn (pPsi H k₁ c) (fun f hf => ?_)
    (fun f _ f' _ h => p_psi_inj H k₁ c hc h)
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
  obtain ⟨hwin, hre⟩ := hf
  rw [p_pnwin_iff] at hwin
  obtain ⟨hv, hfresh⟩ := hwin
  obtain ⟨hr1, hq1, hpt⟩ := p_psi_run H k₁ c hc f
  obtain ⟨xj, hxj, hn⟩ := List.mem_map.mp hre
  set out := OracleComp.run (fun x => H k₁ x.1 + f x.2) c with hout
  set qs := OracleComp.queries (fun x => H k₁ x.1 + f x.2) c with hqs
  have hm : xj.1 ≠ out.1.1 := by
    intro hm
    have hxe : xj = out.1 := Prod.ext hm hn
    apply hfresh
    refine List.mem_map.mpr ⟨xj, hxj, ?_⟩
    rw [hxe]
    exact Prod.ext rfl hv.symm
  have hlog : (OracleComp.queries (fun x => pPsi H k₁ c f x.2) c).map
      (fun x => (x, pPsi H k₁ c f x.2)) = qs.map fun x => (x, H k₁ x.1 + f x.2) := by
    rw [← hq1]
    exact List.map_congr_left fun x hx => by rw [hpt x hx]
  have htrip : ptrip d c (pPsi H k₁ c f) =
      (⟨(xj.1, out.1.1), hm⟩, (H k₁ xj.1 + f xj.2) - out.2) := by
    unfold ptrip
    rw [hlog, ← hr1]
    exact p_dufTriple_eq d out qs (fun x => H k₁ x.1 + f x.2) (hc _) xj hxj hn hm
  rw [htrip]
  change H k₁ xj.1 - H k₁ out.1.1 = (H k₁ xj.1 + f xj.2) - out.2
  rw [hv, hn]
  abel

/-- Wins at a fresh nonce: at most a `1 / |T|` fraction of the functions. -/
private theorem p_card_fresh_le {KH M N T : Type*} [Fintype N] [DecidableEq N] [Fintype T]
    [AddCommGroup T] [DecidableEq T] [DecidableEq M] (H : KH → M → T)
    (c : OracleComp (M × N) T ((M × N) × T)) (k₁ : KH) :
    (Finset.univ.filter fun f : N → T =>
        pnwin (fun (k : KH × (N → T)) (x : M × N) => H k.1 x.1 + k.2 x.2) (k₁, f) c = true ∧
          (OracleComp.run (fun x => H k₁ x.1 + f x.2) c).1.2 ∉
            (OracleComp.queries (fun x => H k₁ x.1 + f x.2) c).map Prod.snd).card *
        Fintype.card T ≤ Fintype.card (N → T) := by
  rw [← Finset.card_univ (α := T), ← Finset.card_product, ← Finset.card_univ (α := N → T)]
  refine Finset.card_le_card_of_injOn
    (fun p => Function.update p.1 (OracleComp.run (fun x => H k₁ x.1 + p.1 x.2) c).1.2 p.2)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
  have key : ∀ f : N → T, (OracleComp.run (fun x => H k₁ x.1 + f x.2) c).1.2 ∉
      (OracleComp.queries (fun x => H k₁ x.1 + f x.2) c).map Prod.snd → ∀ t : T,
      OracleComp.run (fun x => H k₁ x.1 +
          Function.update f (OracleComp.run (fun x => H k₁ x.1 + f x.2) c).1.2 t x.2) c =
        OracleComp.run (fun x => H k₁ x.1 + f x.2) c := by
    intro f hf t
    refine ((OracleComp.run_congr c fun x hx => ?_).1).symm
    rw [Function.update_of_ne]
    rintro he
    exact hf (he ▸ List.mem_map_of_mem (f := Prod.snd) hx)
  rintro ⟨f, t⟩ hf ⟨f', t'⟩ hf' heq
  simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and, Finset.coe_univ,
    Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true] at hf hf' heq
  rw [p_pnwin_iff] at hf hf'
  have hrun : OracleComp.run (fun x => H k₁ x.1 + f x.2) c =
      OracleComp.run (fun x => H k₁ x.1 + f' x.2) c := by
    rw [← key f hf.2 t, ← key f' hf'.2 t', heq]
  have ht : t = t' := by
    have h1 := congrFun heq (OracleComp.run (fun x => H k₁ x.1 + f x.2) c).1.2
    rwa [Function.update_self, hrun, Function.update_self] at h1
  subst ht
  have hval : f (OracleComp.run (fun x => H k₁ x.1 + f x.2) c).1.2 =
      f' (OracleComp.run (fun x => H k₁ x.1 + f' x.2) c).1.2 := by
    have e1 := hf.1.1
    have e2 := hf'.1.1
    rw [hrun] at e1 ⊢
    exact add_left_cancel (e1.symm.trans e2)
  have hf_eq : f = Function.update (Function.update f
      (OracleComp.run (fun x => H k₁ x.1 + f x.2) c).1.2 t)
      (OracleComp.run (fun x => H k₁ x.1 + f x.2) c).1.2
        (f (OracleComp.run (fun x => H k₁ x.1 + f x.2) c).1.2) := by
    rw [Function.update_idem, Function.update_eq_self]
  have hf'_eq : f' = Function.update (Function.update f'
      (OracleComp.run (fun x => H k₁ x.1 + f' x.2) c).1.2 t)
      (OracleComp.run (fun x => H k₁ x.1 + f' x.2) c).1.2
        (f' (OracleComp.run (fun x => H k₁ x.1 + f' x.2) c).1.2) := by
    rw [Function.update_idem, Function.update_eq_self]
  rw [Prod.mk.injEq]
  refine ⟨?_, rfl⟩
  rw [hf_eq, hf'_eq, heq, hval, hrun]

/-- The random-function game for fixed coins: at most `DUFadv[B_H, H] + 1 / |T|` for a forger
that respects nonces. -/
private theorem p_game1_coin {KH M N T : Type*} [Fintype KH] [Nonempty KH] [Fintype N]
    [DecidableEq N] [Fintype T] [AddCommGroup T] [DecidableEq T] [DecidableEq M] (H : KH → M → T)
    (d : {p : M × M // p.1 ≠ p.2} × T) (c : OracleComp (M × N) T ((M × N) × T))
    (hc : ∀ O : M × N → T, ((OracleComp.queries O c).map Prod.snd).Nodup) :
    winProb ((uniformOfFintype (KH × (N → T))).bind fun k =>
        PMF.pure (pnwin (fun (k : KH × (N → T)) (x : M × N) => H k.1 x.1 + k.2 x.2) k c)) ≤
      winProb (differenceGame H ((OracleComp.evalLog (fun _ => uniformOfFintype T) c).map
        fun p => dufTriple d (p.1.1.1, (p.1.1.2, p.1.2))
          (p.2.map fun q => (q.1.1, (q.1.2, q.2))))) + 1 / Fintype.card T := by
  have hb : ((uniformOfFintype (KH × (N → T))).bind fun k =>
      PMF.pure (pnwin (fun (k : KH × (N → T)) (x : M × N) => H k.1 x.1 + k.2 x.2) k c)) =
      (uniformOfFintype (KH × (N → T))).map fun k =>
        pnwin (fun (k : KH × (N → T)) (x : M × N) => H k.1 x.1 + k.2 x.2) k c :=
    PMF.bind_pure_comp _ _
  rw [← p_lazy c hc, PMF.map_comp, Cslib.Crypto.UniversalHashing.winProb_differenceGame_map,
    hb, winProb_map_uniform]
  have hfun : ∀ g : N → T, ((fun p : ((M × N) × T) × List ((M × N) × T) =>
      dufTriple d (p.1.1.1, (p.1.1.2, p.1.2)) (p.2.map fun q => (q.1.1, (q.1.2, q.2)))) ∘
        fun g : N → T => (OracleComp.run (fun x => g x.2) c,
          (OracleComp.queries (fun x => g x.2) c).map fun x => (x, g x.2))) g =
      ptrip d c g := fun g => rfl
  simp only [hfun, tsum_fintype, Cslib.Probability.PMF.uniformOfFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  set A : ℝ := (Fintype.card KH : ℝ) with hA
  set F : ℝ := (Fintype.card (N → T) : ℝ) with hF
  set Tc : ℝ := (Fintype.card T : ℝ) with hTc
  have hA0 : 0 < A := by rw [hA]; exact_mod_cast Fintype.card_pos
  have hF0 : 0 < F := by rw [hF]; exact_mod_cast Fintype.card_pos
  have hT0 : 0 < Tc := by rw [hTc]; exact_mod_cast Fintype.card_pos
  have hW : ((Finset.univ.filter fun k : KH × (N → T) =>
      pnwin (fun (k : KH × (N → T)) (x : M × N) => H k.1 x.1 + k.2 x.2) k c = true).card : ℝ) =
      ∑ k₁ : KH, ((Finset.univ.filter fun f : N → T =>
        pnwin (fun (k : KH × (N → T)) (x : M × N) => H k.1 x.1 + k.2 x.2) (k₁, f) c =
          true).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.card_filter]
    push_cast
    rfl
  have hsplit : ∀ k₁ : KH, ((Finset.univ.filter fun f : N → T =>
      pnwin (fun (k : KH × (N → T)) (x : M × N) => H k.1 x.1 + k.2 x.2) (k₁, f) c =
        true).card : ℝ) ≤ F / Tc + ((Finset.univ.filter fun g : N → T =>
          H k₁ (ptrip d c g).1.1.1 - H k₁ (ptrip d c g).1.1.2 = (ptrip d c g).2).card : ℝ) := by
    intro k₁
    have h1 := p_card_fresh_le H c k₁
    have h2 := p_card_reuse_le H d c hc k₁
    rw [← Finset.card_filter_add_card_filter_not
      (p := fun f : N → T => (OracleComp.run (fun x => H k₁ x.1 + f x.2) c).1.2 ∉
        (OracleComp.queries (fun x => H k₁ x.1 + f x.2) c).map Prod.snd)]
    simp only [Finset.filter_filter, not_not]
    push_cast
    have h1' : ((Finset.univ.filter fun f : N → T =>
        pnwin (fun (k : KH × (N → T)) (x : M × N) => H k.1 x.1 + k.2 x.2) (k₁, f) c = true ∧
          (OracleComp.run (fun x => H k₁ x.1 + f x.2) c).1.2 ∉
            (OracleComp.queries (fun x => H k₁ x.1 + f x.2) c).map Prod.snd).card : ℝ) ≤
        F / Tc := by
      rw [le_div_iff₀ hT0, hF, hTc]
      exact_mod_cast h1
    have h2' := (Nat.cast_le (α := ℝ)).mpr h2
    linarith
  have hdc : ∑ k₁ : KH, ((Finset.univ.filter fun g : N → T =>
      H k₁ (ptrip d c g).1.1.1 - H k₁ (ptrip d c g).1.1.2 = (ptrip d c g).2).card : ℝ) =
      ∑ g : N → T, ((Finset.univ.filter fun k : KH =>
        H k (ptrip d c g).1.1.1 - H k (ptrip d c g).1.1.2 = (ptrip d c g).2).card : ℝ) := by
    simp only [Finset.card_filter]
    push_cast
    exact Finset.sum_comm
  have hcard : (Fintype.card (KH × (N → T)) : ℝ) = A * F := by
    rw [Fintype.card_prod, hA, hF]
    push_cast
    ring
  rw [hcard, hW]
  have hsum := Finset.sum_le_sum fun k₁ (_ : k₁ ∈ Finset.univ) => hsplit k₁
  rw [Finset.sum_add_distrib, hdc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [div_le_iff₀ (mul_pos hA0 hF0)]
  have hrhs : (∑ g : N → T, F⁻¹ * (((Finset.univ.filter fun k : KH =>
      H k (ptrip d c g).1.1.1 - H k (ptrip d c g).1.1.2 = (ptrip d c g).2).card : ℝ) / A) +
        1 / Tc) * (A * F) =
      ∑ g : N → T, ((Finset.univ.filter fun k : KH =>
        H k (ptrip d c g).1.1.1 - H k (ptrip d c g).1.1.2 = (ptrip d c g).2).card : ℝ) +
        A * F / Tc := by
    rw [add_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun g _ => ?_
      field_simp
    · field_simp
  rw [hrhs]
  have : (Fintype.card KH : ℝ) * (F / Tc) = A * F / Tc := by rw [hA]; ring
  linarith

/-- The difference experiment of a mixture is the mixture of the experiments. -/
private theorem p_differenceGame_bind {KH M T α : Type*} [Fintype KH] [Nonempty KH] [AddCommGroup T]
    (H : KH → M → T) (μ : PMF α) (f : α → PMF ({p : M × M // p.1 ≠ p.2} × T)) :
    differenceGame H (μ.bind f) = μ.bind fun a => differenceGame H (f a) := by
  simp only [differenceGame, PMF.bind_bind]

/-- The random-function game as a mixture over the forger's coins. -/
private theorem p_game1_eq {KH M N T S : Type*} [Fintype KH] [Nonempty KH] [Fintype N]
    [DecidableEq N] [Fintype T] [AddCommGroup T] [DecidableEq T] [DecidableEq M] (H : KH → M → T)
    (A : MACForger (M × N) T S) :
    macStrongGame (nonceCarterWegman H fun f : N → T => f) A =
      A.coins.bind fun s => (uniformOfFintype (KH × (N → T))).bind fun k =>
        PMF.pure (pnwin (fun (k : KH × (N → T)) (x : M × N) => H k.1 x.1 + k.2 x.2) k
          (A.forge s)) := by
  unfold nonceCarterWegman
  rw [p_macStrongGame_prfMac_eq, PMF.bind_comm]

/-- With no two distinct messages, the random-function game is won only at fresh nonces. -/
private theorem p_game1_coin_trivial {KH M N T : Type*} [Fintype KH] [Nonempty KH] [Fintype N]
    [DecidableEq N] [Fintype T] [AddCommGroup T] [DecidableEq T] [DecidableEq M]
    (H : KH → M → T) (hM : ∀ m m' : M, m = m') (c : OracleComp (M × N) T ((M × N) × T)) :
    winProb ((uniformOfFintype (KH × (N → T))).bind fun k =>
        PMF.pure (pnwin (fun (k : KH × (N → T)) (x : M × N) => H k.1 x.1 + k.2 x.2) k c)) ≤
      1 / Fintype.card T := by
  have hb : ((uniformOfFintype (KH × (N → T))).bind fun k =>
      PMF.pure (pnwin (fun (k : KH × (N → T)) (x : M × N) => H k.1 x.1 + k.2 x.2) k c)) =
      (uniformOfFintype (KH × (N → T))).map fun k =>
        pnwin (fun (k : KH × (N → T)) (x : M × N) => H k.1 x.1 + k.2 x.2) k c :=
    PMF.bind_pure_comp _ _
  rw [hb, winProb_map_uniform]
  have hA0 : (0 : ℝ) < Fintype.card KH := by exact_mod_cast Fintype.card_pos
  have hF0 : (0 : ℝ) < Fintype.card (N → T) := by exact_mod_cast Fintype.card_pos
  have hT0 : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  have hsub : ∀ k₁ : KH, (Finset.univ.filter fun f : N → T =>
      pnwin (fun (k : KH × (N → T)) (x : M × N) => H k.1 x.1 + k.2 x.2) (k₁, f) c = true) ⊆
      Finset.univ.filter fun f : N → T =>
        pnwin (fun (k : KH × (N → T)) (x : M × N) => H k.1 x.1 + k.2 x.2) (k₁, f) c = true ∧
          (OracleComp.run (fun x => H k₁ x.1 + f x.2) c).1.2 ∉
            (OracleComp.queries (fun x => H k₁ x.1 + f x.2) c).map Prod.snd := by
    intro k₁ f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    refine ⟨hf, fun hre => ?_⟩
    rw [p_pnwin_iff] at hf
    obtain ⟨hv, hfresh⟩ := hf
    obtain ⟨xj, hxj, hn⟩ := List.mem_map.mp hre
    have hxe : xj = (OracleComp.run (fun x => H k₁ x.1 + f x.2) c).1 := Prod.ext (hM _ _) hn
    apply hfresh
    refine List.mem_map.mpr ⟨xj, hxj, ?_⟩
    rw [hxe]
    exact Prod.ext rfl hv.symm
  have hk : ∀ k₁ : KH, ((Finset.univ.filter fun f : N → T =>
      pnwin (fun (k : KH × (N → T)) (x : M × N) => H k.1 x.1 + k.2 x.2) (k₁, f) c =
        true).card : ℝ) ≤ Fintype.card (N → T) / Fintype.card T := by
    intro k₁
    rw [le_div_iff₀ hT0]
    have h := (Finset.card_le_card (hsub k₁))
    have h1 := p_card_fresh_le H c k₁
    exact_mod_cast le_trans (Nat.mul_le_mul_right _ h) h1
  have hW : ((Finset.univ.filter fun k : KH × (N → T) =>
      pnwin (fun (k : KH × (N → T)) (x : M × N) => H k.1 x.1 + k.2 x.2) k c = true).card : ℝ) =
      ∑ k₁ : KH, ((Finset.univ.filter fun f : N → T =>
        pnwin (fun (k : KH × (N → T)) (x : M × N) => H k.1 x.1 + k.2 x.2) (k₁, f) c =
          true).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [hW, Fintype.card_prod, Nat.cast_mul, div_le_div_iff₀ (mul_pos hA0 hF0) hT0]
  have hsum := Finset.sum_le_sum fun k₁ (_ : k₁ ∈ Finset.univ) => hk k₁
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have h2 : (Fintype.card KH : ℝ) * (Fintype.card (N → T) / Fintype.card T) * Fintype.card T =
      1 * (Fintype.card KH * Fintype.card (N → T)) := by
    field_simp
  nlinarith

/-- **Game 0 is the real world of `B_F`** (Boneh and Shoup, proof of Theorem 7.10). For a forger
`A` with uniform coins on a finite nonempty type `S`, the strong forgery experiment against the
nonce-based Carter–Wegman MAC built from `F` (Attack Game 7.4) has the same distribution as the
real world of the PRF experiment for `F` with the PRF adversary `noncePrfReduction H A.forge`.
The forger need not respect nonces here. -/
theorem macStrongGame_nonceCarterWegman_eq_prfReal {KH KF M N T S : Type*} [Fintype KH]
    [Nonempty KH] [Fintype KF] [Nonempty KF] [DecidableEq N] [AddCommGroup T] [DecidableEq T]
    [DecidableEq M] [Fintype S] [Nonempty S]
    (H : KH → M → T) (F : KF → N → T) (A : MACForger (M × N) T S)
    (hcoins : A.coins = uniformOfFintype S) :
    macStrongGame (nonceCarterWegman H F) A = PRF.prfReal F (noncePrfReduction H A.forge) := by
  have hrun : ∀ (k₁ : KH) (k₂ : KF) (s : S),
      (noncePrfReduction H A.forge (k₁, s)).run (F k₂) =
        pnwin (fun (k : KH × KF) (x : M × N) => H k.1 x.1 + F k.2 x.2) (k₁, k₂)
          (A.forge s) := by
    intro k₁ k₂ s
    rw [noncePrfReduction, p_run_nonceMacReduction, List.append_nil, pnwin, Bool.decide_and]
  unfold nonceCarterWegman
  rw [p_macStrongGame_prfMac_eq, hcoins]
  simp only [PRF.prfReal]
  conv_lhs => simp only [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.bind_bind,
    PMF.bind_map]
  conv_lhs => rw [PMF.bind_comm]
  conv_rhs => simp only [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind,
    PMF.map_comp]
  simp only [Function.comp_apply]
  congr 1
  funext k₂
  congr 1
  funext k₁
  rw [← PMF.bind_pure_comp]
  congr 1
  funext s
  simp only [Function.comp_apply, hrun]

/-- **The PRF step** (Boneh and Shoup, proof of Theorem 7.10). For a forger `A` with uniform
coins on a finite nonempty type, the advantage between the strong forgery experiments against
the nonce-based Carter–Wegman MAC built from `F` and against the one built from a truly random
function `f : N → T`, which serves as its own key, equals the PRF advantage of
`noncePrfReduction H A.forge` against `F`. -/
theorem advantage_macStrongGame_nonceCarterWegman_eq_prfAdvantage {KH KF M N T S : Type*}
    [Fintype KH] [Nonempty KH] [Fintype KF] [Nonempty KF] [Fintype N] [DecidableEq N]
    [Fintype T] [AddCommGroup T] [DecidableEq T] [DecidableEq M] [Fintype S] [Nonempty S]
    (H : KH → M → T) (F : KF → N → T) (A : MACForger (M × N) T S)
    (hcoins : A.coins = uniformOfFintype S) :
    advantage (macStrongGame (nonceCarterWegman H F) A)
        (macStrongGame (nonceCarterWegman H fun f : N → T => f) A) =
      PRF.prfAdvantage F (noncePrfReduction H A.forge) := by
  have h0 := macStrongGame_nonceCarterWegman_eq_prfReal H F A hcoins
  have h1 := macStrongGame_nonceCarterWegman_eq_prfReal H (fun f : N → T => f) A hcoins
  have hRand : PRF.prfReal (fun f : N → T => f) (noncePrfReduction H A.forge) =
      PRF.prfRand (noncePrfReduction H A.forge) := rfl
  rw [h0, h1, hRand]
  rfl

/-- **The difference adversary `B_H`** (Boneh and Shoup, proof of Theorem 7.10). For a forger `A`
against a MAC on message–nonce pairs and a default triple `d`, `B_H` draws `A`'s coins and runs
`A`, answering each tagging query with a fresh uniform tag in `T`, which depends on no key. On
the forgery `((m, ν), v)` and the answered queries `((mⱼ, νⱼ), vⱼ)`, in order, it outputs
`dufTriple d` of the run, read with the nonces as randomizers: the triple `(mⱼ, m, vⱼ - v)` for
the first answered query with `νⱼ = ν` and `mⱼ ≠ m`, or `d` if there is none. This is the law of
its output, an adversary of the key-blind difference experiment
`UniversalHashing.differenceGame`. -/
noncomputable def nonceDufReduction {M N T S : Type*} [DecidableEq M] [DecidableEq N]
    [Fintype T] [AddCommGroup T] (A : MACForger (M × N) T S)
    (d : {p : M × M // p.1 ≠ p.2} × T) : PMF ({p : M × M // p.1 ≠ p.2} × T) :=
  A.coins.bind fun s =>
    (OracleComp.evalLog (fun _ => uniformOfFintype T) (A.forge s)).map fun p =>
      dufTriple d (p.1.1.1, (p.1.1.2, p.1.2)) (p.2.map fun q => (q.1.1, (q.1.2, q.2)))

/-- **The random-function game** (Boneh and Shoup, proof of Theorem 7.10). Against the
nonce-based Carter–Wegman MAC built from a truly random function `f : N → T`, which serves as its
own key, a nonce-respecting forger with any coins forges with probability at most
`DUFadv[B_H, H] + 1 / |T|`, for every default triple `d` of `B_H`. -/
theorem winProb_macStrongGame_nonceCarterWegman_randomFunction_le_differenceGame
    {KH M N T S : Type*} [Fintype KH] [Nonempty KH] [Fintype N] [DecidableEq N] [Fintype T]
    [AddCommGroup T] [DecidableEq T] [DecidableEq M] (H : KH → M → T)
    (A : MACForger (M × N) T S) (hA : A.NonceRespecting) (d : {p : M × M // p.1 ≠ p.2} × T) :
    winProb (macStrongGame (nonceCarterWegman H fun f : N → T => f) A) ≤
      winProb (differenceGame H (nonceDufReduction A d)) + 1 / Fintype.card T := by
  -- A forgery at a fresh nonce must guess the uniform pad `f(ν)`; one at the nonce of a
  -- tagging query must predict a hash difference. `p_game1_coin` bounds the two counts.
  rw [p_game1_eq, nonceDufReduction, p_differenceGame_bind]
  exact winProb_bind_le _ _ _ (by positivity) fun s _ => p_game1_coin H d (A.forge s) (hA s)

/-- **Theorem 7.10** (Boneh and Shoup, Section 7.5). For a nonce-respecting forger `A` with
uniform coins on a finite nonempty type, the probability of a strong forgery against the
nonce-based Carter–Wegman MAC built from `F` (Attack Game 7.4) is at most
`PRFadv[B_F, F] + DUFadv[B_H, H] + 1 / |T|`, with `B_F = noncePrfReduction H A.forge` and
`B_H = nonceDufReduction A d` for any default triple `d`. Unlike bound (7.24) of Theorem 7.9, the
bound has no randomizer-collision term and needs no query budget. -/
theorem winProb_macStrongGame_nonceCarterWegman_le_differenceGame {KH KF M N T S : Type*}
    [Fintype KH] [Nonempty KH] [Fintype KF] [Nonempty KF] [Fintype N] [DecidableEq N]
    [Fintype T] [AddCommGroup T] [DecidableEq T] [DecidableEq M] [Fintype S] [Nonempty S]
    (H : KH → M → T) (F : KF → N → T) (A : MACForger (M × N) T S)
    (hcoins : A.coins = uniformOfFintype S) (hA : A.NonceRespecting)
    (d : {p : M × M // p.1 ≠ p.2} × T) :
    winProb (macStrongGame (nonceCarterWegman H F) A) ≤
      PRF.prfAdvantage F (noncePrfReduction H A.forge) +
        winProb (differenceGame H (nonceDufReduction A d)) + 1 / Fintype.card T := by
  have hstep := advantage_macStrongGame_nonceCarterWegman_eq_prfAdvantage H F A hcoins
  have h1 := winProb_macStrongGame_nonceCarterWegman_randomFunction_le_differenceGame H A
    hA d
  rw [advantage] at hstep
  have habs := le_abs_self (winProb (macStrongGame (nonceCarterWegman H F) A) -
    winProb (macStrongGame (nonceCarterWegman H fun f : N → T => f) A))
  linarith

/-- **The random-function game for an `ε`-DUF.** If `H` is an `ε`-DUF in the per-pair form of
Definition 7.5, then against the nonce-based Carter–Wegman MAC built from a truly random function
`f : N → T` a nonce-respecting forger with any coins forges with probability at most
`ε + 1 / |T|`. -/
theorem IsDifferenceUnpredictable.winProb_macStrongGame_nonceCarterWegman_randomFunction_le
    {KH M N T S : Type*} [Fintype KH] [Nonempty KH] [Fintype N] [DecidableEq N] [Fintype T]
    [AddCommGroup T] [DecidableEq T] [DecidableEq M] {H : KH → M → T} {ε : ℝ}
    (h : IsDifferenceUnpredictable H ε) (A : MACForger (M × N) T S) (hA : A.NonceRespecting) :
    winProb (macStrongGame (nonceCarterWegman H fun f : N → T => f) A) ≤
      ε + 1 / Fintype.card T := by
  by_cases hM : ∃ m₀ m₁ : M, m₀ ≠ m₁
  · obtain ⟨m₀, m₁, hne⟩ := hM
    have h1 := winProb_macStrongGame_nonceCarterWegman_randomFunction_le_differenceGame H A
      hA (⟨(m₀, m₁), hne⟩, 0)
    have h2 := ((isDifferenceUnpredictable_iff_forall_winProb_differenceGame_le H ε).mp h).2
      (nonceDufReduction A (⟨(m₀, m₁), hne⟩, 0))
    linarith
  · push Not at hM
    have hε : 0 ≤ ε := h.2.1
    rw [p_game1_eq]
    have h1 : winProb (A.coins.bind fun s => (uniformOfFintype (KH × (N → T))).bind fun k =>
        PMF.pure (pnwin (fun (k : KH × (N → T)) (x : M × N) => H k.1 x.1 + k.2 x.2) k
          (A.forge s))) ≤
        winProb (A.coins.bind fun _ => PMF.pure false) + 1 / Fintype.card T :=
      winProb_bind_le A.coins _ _ (by positivity) fun s _ => by
        have h0 : winProb (PMF.pure false) = 0 := by simp [winProb]
        rw [h0, zero_add]
        exact p_game1_coin_trivial H hM (A.forge s)
    have h0 : winProb (A.coins.bind fun _ => PMF.pure false) = 0 := by
      simp [PMF.bind_const, winProb]
    linarith

/-- **The nonce-based Carter–Wegman MAC with an `ε`-DUF** (Boneh and Shoup, Theorem 7.10 with the
difference advantage bounded by `ε`). If `H` is an `ε`-DUF in the per-pair form of
Definition 7.5, then a nonce-respecting forger with uniform coins on a finite nonempty type forges
against the MAC built from any keyed function `F` with probability at most
`PRFadv[B_F, F] + ε + 1 / |T|`, with `B_F = noncePrfReduction H A.forge`. -/
theorem IsDifferenceUnpredictable.winProb_macStrongGame_nonceCarterWegman_le
    {KH KF M N T S : Type*} [Fintype KH] [Nonempty KH] [Fintype KF] [Nonempty KF] [Fintype N]
    [DecidableEq N] [Fintype T] [AddCommGroup T] [DecidableEq T] [DecidableEq M] [Fintype S]
    [Nonempty S] {H : KH → M → T} {ε : ℝ} (h : IsDifferenceUnpredictable H ε)
    (F : KF → N → T) (A : MACForger (M × N) T S) (hcoins : A.coins = uniformOfFintype S)
    (hA : A.NonceRespecting) :
    winProb (macStrongGame (nonceCarterWegman H F) A) ≤
      PRF.prfAdvantage F (noncePrfReduction H A.forge) + ε + 1 / Fintype.card T := by
  have hstep := advantage_macStrongGame_nonceCarterWegman_eq_prfAdvantage H F A hcoins
  have h1 :=
    IsDifferenceUnpredictable.winProb_macStrongGame_nonceCarterWegman_randomFunction_le h A hA
  rw [advantage] at hstep
  have habs := le_abs_self (winProb (macStrongGame (nonceCarterWegman H F) A) -
    winProb (macStrongGame (nonceCarterWegman H fun f : N → T => f) A))
  linarith

end Cslib.Crypto.CarterWegman
