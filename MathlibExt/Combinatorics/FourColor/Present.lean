/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/present.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Hubcap
public import MathlibExt.Combinatorics.FourColor.RedPart
public import MathlibExt.Combinatorics.FourColor.Coloring
public import MathlibExt.Combinatorics.FourColor.ColoringCubic

/-!
# Presentations

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present.v`).

Robertson, Sanders, Seymour and Thomas exclude each hub arity `5, …, 11` by a *presentation*: a
case analysis on the arities around the hub, whose cases are closed by symmetry with an earlier
case, by finding a reducible configuration (`redpart`), or by a hubcap (`hubcapFit`). Gonthier
writes presentations as Coq tactic scripts; here they are data, `Script` trees, checked by the
function `checkScript`, which the kernel evaluates. A script tree may contain holes standing for
subtrees checked separately, so that the evaluation of one presentation can be split across
many declarations.

## Main definitions

* `Script`: presentation scripts (`split`, `similar`, `reducible`, `hubcap`, `hubcapCut`,
  `hole`).
* `checkScript`: the script checker.
* `ValidHub`, `Successful`, `ForcedPart`, `SucceedsIn`: the meaning of presentation goals.
* `CheckHyps`: the hypotheses under which the checker is sound.

## Main statements

* `checkScript_sound`: a successful check proves its goal (Gonthier's `succeed_by_*` lemmas).
* `arity_ne_of_check`: a successful presentation excludes a hub arity (Gonthier's
  `exclude_arity`).
* `not_minimalCounterExample_of_check`: excluding the arities `5, …, 11` rules out minimal
  counterexamples (the argument of Gonthier's `unavoidability`).

## References

* G. Gonthier, *Formal proof — the four-color theorem*, Notices Amer. Math. Soc. 55 (2008).
* N. Robertson, D. P. Sanders, P. D. Seymour, R. Thomas, *The four-colour theorem*, J. Combin.
  Theory Ser. B 70 (1997), 2–44.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- **Presentation scripts**, Gonthier's presentation tactics as data:
* `split i j k lo labeled l r` is `Pcase`: split the range at location `i` of subpart `j` at `k`;
  `l` handles the `lo` side and `r` the other side, and if `labeled` the context of `r` is
  extended with the part of the `l` case;
* `similar idx j mir` is `Similar to`: the current part, reflected if `mir` and rotated by `j`,
  is contained in the context part number `idx`;
* `reducible` is `Reducible`: `redpart` accepts the current part;
* `hubcap hc` is `Hubcap`: the hubcap `hc` covers the hub and fits the current part;
* `hubcapCut hc cs` is `Hubcap` with the dual bound searches cut by `cs` (see `C2Cut`);
* `hole k` stands for a subtree checked separately, recorded at index `k` of a hole table. -/
inductive Script
  /-- `Pcase`: split at location `i` of subpart `j` at arity `k`. -/
  | split (i : SubpartLoc) (j k : ℕ) (lo labeled : Bool) (l r : Script)
  /-- `Similar to`: inclusion in a context part after reflection and rotation. -/
  | similar (idx j : ℕ) (mir : Bool)
  /-- `Reducible`: the part contains a reducible configuration. -/
  | reducible
  /-- `Hubcap`: discharging bound. -/
  | hubcap (hc : Hubcap)
  /-- `Hubcap`, with the dual bound searches cut. -/
  | hubcapCut (hc : Hubcap) (cs : List C2Cut)
  /-- A subtree checked separately. -/
  | hole (k : ℕ)
  deriving Repr, Inhabited

/-- A checking goal: a context of parts already ruled out, the generalisation `p0` of the
current part, and the current part `p`. -/
abbrev ScriptGoal := List Part × Part × Part

section Check

variable (redp : Part → Bool) (fork : ℕ → List Part × List Part) (holes : List ScriptGoal)
  (c2holes : List (Part × ℕ × ℤ × List C2Dir))

/-- **Script checker**, the computational content of Gonthier's `succeed_by_split`,
`succeed_by_similarity`, `succeed_by_reducibility` and `succeed_by_hubcap`:
`checkScript ctx p0 p s` checks that `s` rules out `p` given that the parts of `ctx` are ruled
out and every hub fitting `p0` fits `p`. A `hole k` succeeds when entry `k` of `holes` is
`(ctx, p0, p)`; the cut hubcap searches refer to the table `c2holes`. -/
def checkScript : List Part → Part → Part → Script → Bool
  | ctx, p0, p, .split i j k lo lab sl sr =>
    let pl := splitPart i j k lo p
    let pr := splitPart i j k (!lo) p
    let p0l := if goodSplit i j k p0 then splitPart i j k lo p0 else pl
    goodSplit i j k p && checkScript ctx p0l pl sl &&
      checkScript (if lab then p0l :: ctx else ctx) p0 pr sr
  | ctx, _, p, .similar idx j mir =>
    let ps := ctx.getD idx .nil
    let p2 := Part.rot j (if mir then Part.mirror p else p)
    ps.size == p2.size && (match cmpPart p2 ps with | .subset => true | _ => false)
  | _, _, p, .reducible => redp p
  | _, _, p, .hubcap hc =>
    let f := fork p.size
    hubcapCover p.size hc && hubcapFit p.size redp f.1 f.2 p hc
  | _, _, p, .hubcapCut hc cs =>
    let f := fork p.size
    hubcapCover p.size hc && hubcapFitCut p.size redp f.1 f.2 c2holes p hc cs
  | ctx, p0, p, .hole k =>
    match holes[k]? with
    | some g => decide (g = (ctx, p0, p))
    | none => false

end Check

/-! ### Soundness -/

/-- **Valid hubs** (Gonthier's `valid_hub`): `x` is a dart of a minimal counterexample `G` with
a positive discharge score. -/
def ValidHub (G : Hypermap) (x : G.Dart) : Prop := G.MinimalCounterExample ∧ 0 < G.dscore x

/-- **Ruled-out parts** (Gonthier's `successful`): no valid hub fits `p` exactly. -/
def Successful (p : Part) : Prop := ∀ (G : Hypermap) (x : G.Dart), ValidHub G x → ¬ G.ExactFitp x p

/-- **Forced parts** (Gonthier's `forced_part`): every valid hub fitting `p0` fits `p`. -/
def ForcedPart (p0 p : Part) : Prop :=
  ∀ (G : Hypermap) (x : G.Dart), ValidHub G x → G.ExactFitp x p0 → G.ExactFitp x p

/-- **Presentation goals** (Gonthier's `succeeds_in`): if `p0` forces `p`, then `p` is ruled
out. -/
def SucceedsIn (p0 p : Part) : Prop := ForcedPart p0 p → Successful p

/-- A checking goal `(ctx, p0, p)` holds: if the parts of `ctx` are ruled out, then `p` succeeds
in `p0`. -/
def ScriptGoal.Holds (g : ScriptGoal) : Prop := (∀ q ∈ g.1, Successful q) → SucceedsIn g.2.1 g.2.2

open Hypermap in
/-- **Script checker soundness**, Gonthier's `succeed_by_split`, `succeed_by_similarity`,
`succeed_by_reducibility` and `succeed_by_hubcap`: if `redp` rejects every part fitting a dart
of a minimal counterexample, `fork` is the rule fork, minimal counterexamples are plain, cubic
and pentagonal, valid hubs stay valid in the mirror map, every hole goal holds and every cut
hubcap search entry holds, then a successful `checkScript` proves its goal. -/
theorem checkScript_sound (redp : Part → Bool) (fork : ℕ → List Part × List Part)
    (holes : List ScriptGoal) (c2holes : List (Part × ℕ × ℤ × List C2Dir))
    (hred : ∀ G : Hypermap, G.MinimalCounterExample → ∀ (x : G.Dart) (q : Part), redp q = true →
      ¬ G.ExactFitp x q)
    (hfork : ∀ n, fork n = druleFork n)
    (hgeo : ∀ G : Hypermap, G.MinimalCounterExample → G.PlainCubicPentagonal)
    (hmirror : ∀ (G : Hypermap) (x : G.Dart), ValidHub G x → ValidHub G.mirror x)
    (hholes : ∀ g ∈ holes, ScriptGoal.Holds g)
    (hc2 : ∀ e ∈ c2holes, c2At e.1.size redp (fork e.1.size).1 (fork e.1.size).2 e = true) :
    ∀ (s : Script) (ctx : List Part) (p0 p : Part),
      checkScript redp fork holes c2holes ctx p0 p s = true → ScriptGoal.Holds (ctx, p0, p) := by
  intro s
  induction s with
  | split i j k lo lab sl sr ihl ihr =>
    intro ctx p0 p h hctx hforced
    simp only [checkScript, Bool.and_eq_true] at h
    obtain ⟨⟨hgood, hl⟩, hr⟩ := h
    have hspl : ∀ (G : Hypermap) (x : G.Dart) (b : Bool), ValidHub G x →
        (G.ExactFitp x (splitPart i j k b p) ↔
          (b ^^ decide (k < G.arity (G.locDart i (G.face^[j] x)))) = true ∧ G.ExactFitp x p) :=
      fun G x b hx => exactFitp_splitPart (hgeo G hx.1).pentagonal hgood b x
    -- the left case
    have hforcedl : ForcedPart (if goodSplit i j k p0 = true then splitPart i j k lo p0
        else splitPart i j k lo p) (splitPart i j k lo p) := by
      intro G x hx hfit
      split at hfit
      · next hg0 =>
        rw [exactFitp_splitPart (hgeo G hx.1).pentagonal hg0] at hfit
        exact (hspl G x lo hx).2 ⟨hfit.1, hforced G x hx hfit.2⟩
      · exact hfit
    have hpl : Successful (splitPart i j k lo p) := ihl _ _ _ hl (fun q hq => hctx q hq) hforcedl
    have hp0l : Successful (if goodSplit i j k p0 = true then splitPart i j k lo p0
        else splitPart i j k lo p) := by
      intro G x hx hfit
      exact hpl G x hx (hforcedl G x hx hfit)
    have hforcedr : ForcedPart p0 (splitPart i j k (!lo) p) := by
      intro G x hx hfit
      have hfp := hforced G x hx hfit
      rw [hspl G x (!lo) hx]
      refine ⟨?_, hfp⟩
      by_contra hc
      apply hpl G x hx
      rw [hspl G x lo hx]
      refine ⟨?_, hfp⟩
      cases lo <;> simp_all
    have hpr : Successful (splitPart i j k (!lo) p) := by
      refine ihr _ _ _ hr (fun q hq => ?_) hforcedr
      cases lab
      · exact hctx q (by simpa using hq)
      · simp only [↓reduceIte, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact hp0l
        · exact hctx q hq
    intro G x hx hfit
    by_cases hc : (lo ^^ decide (k < G.arity (G.locDart i (G.face^[j] x)))) = true
    · exact hpl G x hx ((hspl G x lo hx).2 ⟨hc, hfit⟩)
    · exact hpr G x hx ((hspl G x (!lo) hx).2 ⟨by cases lo <;> simp_all, hfit⟩)
  | similar idx j mir =>
    intro ctx p0 p h hctx _ G x hx hfit
    simp only [checkScript, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hsz, hcmp⟩ := h
    set ps := ctx.getD idx .nil
    set p1 := if mir = true then Part.mirror p else p
    -- a valid hub in `G1` fitting `p1`
    obtain ⟨G1, x1, hx1, hfit1⟩ : ∃ (G1 : Hypermap) (x1 : G1.Dart), ValidHub G1 x1 ∧
        G1.ExactFitp x1 p1 := by
      cases mir
      · exact ⟨G, x, hx, hfit⟩
      · refine ⟨G.mirror, x, hmirror G x hx, ?_⟩
        have hpc := (hgeo G hx.1).toPlainCubic
        change G.mirror.ExactFitp x (Part.mirror p)
        rw [← exactFitp_mirror hpc, Part.mirror_mirror]
        exact hfit
    -- rotate
    obtain ⟨y, hy, hfity⟩ : ∃ y : G1.Dart, ValidHub G1 y ∧ G1.ExactFitp y (Part.rot j p1) := by
      by_cases hj : j ≤ p1.size
      · refine ⟨G1.face^[j] x1, ⟨hx1.1, ?_⟩, (exactFitp_rot hj x1).mp hfit1⟩
        rw [← dscore_of_cface (G1.cface_face_iterate x1 j)]
        exact hx1.2
      · refine ⟨x1, hx1, ?_⟩
        rw [Part.rot_of_size_le (by omega)]
        exact hfit1
    have hfitps : G1.ExactFitp y ps := by
      refine ⟨by rw [hfity.1, hsz], ?_⟩
      have := G1.fitp_cmp hfity.2 ps
      split at hcmp
      · next hc => rw [hc] at this; exact this
      · simp at hcmp
    by_cases hidx : idx < ctx.length
    · have hmem : ps ∈ ctx := by
        simp only [ps, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx,
          Option.getD_some]
        exact List.getElem_mem hidx
      exact hctx ps hmem G1 y hy hfitps
    · have hps : ps = .nil := by
        simp only [ps, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (show ctx.length ≤ idx by omega), Option.getD_none]
      have := hfitps.1
      rw [hps] at this
      exact absurd this (Nat.pos_iff_ne_zero.mp (G1.arity_pos y))
  | reducible =>
    intro ctx p0 p h _ _ G x hx
    exact hred G hx.1 x p h
  | hubcap hc =>
    intro ctx p0 p h _ _ G x hx
    simp only [checkScript, Bool.and_eq_true, hfork] at h
    exact not_exactFitp_of_hubcap (hgeo G hx.1) (fun q y hq => hred G hx.1 y q hq) h.1 h.2 hx.2
  | hubcapCut hc cs =>
    intro ctx p0 p h _ _ G x hx
    simp only [checkScript, Bool.and_eq_true] at h
    have hfit := hubcapFit_of_cut (nhub := p.size)
      (fun e he hsz => by have := hc2 e he; rwa [hsz] at this) rfl hc cs h.2
    rw [hfork] at hfit
    exact not_exactFitp_of_hubcap (hgeo G hx.1) (fun q y hq => hred G hx.1 y q hq) h.1 hfit hx.2
  | hole k =>
    intro ctx p0 p h
    simp only [checkScript] at h
    split at h
    · next g hg =>
      have := hholes g (List.mem_of_getElem? hg)
      rw [decide_eq_true_eq] at h
      rw [← h]
      exact this
    · simp at h

/-- The hypotheses of `checkScript_sound`: `redp` rejects every part fitting a dart of a minimal
counterexample, `fork` is the rule fork, minimal counterexamples are plain, cubic and pentagonal,
and valid hubs stay valid in mirror maps. -/
structure CheckHyps (redp : Part → Bool) (fork : ℕ → List Part × List Part) : Prop where
  /-- `redp` rejects every part fitting a dart of a minimal counterexample. -/
  red : ∀ G : Hypermap, G.MinimalCounterExample → ∀ (x : G.Dart) (q : Part), redp q = true →
    ¬ G.ExactFitp x q
  /-- `fork` is the rule fork. -/
  fork_eq : ∀ n, fork n = druleFork n
  /-- Minimal counterexamples are plain, cubic and pentagonal. -/
  geo : ∀ G : Hypermap, G.MinimalCounterExample → G.PlainCubicPentagonal
  /-- Valid hubs stay valid in mirror maps. -/
  mirror : ∀ (G : Hypermap) (x : G.Dart), ValidHub G x → ValidHub G.mirror x

/-- Under `CheckHyps`, a successful check of a script without holes, whose cut hubcap search
entries pass `c2At`, proves its goal. -/
theorem ScriptGoal.holds_of_check {redp : Part → Bool} {fork : ℕ → List Part × List Part}
    (h : CheckHyps redp fork) {c2holes : List (Part × ℕ × ℤ × List C2Dir)}
    (hc2 : ∀ e ∈ c2holes, c2At e.1.size redp (fork e.1.size).1 (fork e.1.size).2 e = true)
    {g : ScriptGoal} {s : Script}
    (hc : checkScript redp fork [] c2holes g.1 g.2.1 g.2.2 s = true) : g.Holds :=
  checkScript_sound redp fork [] c2holes h.red h.fork_eq h.geo h.mirror (by simp) hc2 s _ _ _ hc

/-- The goals of a concatenation of goal lists hold if those of both lists hold. -/
theorem ScriptGoal.holds_append {l₁ l₂ : List ScriptGoal} (h₁ : ∀ g ∈ l₁, g.Holds)
    (h₂ : ∀ g ∈ l₂, g.Holds) : ∀ g ∈ l₁ ++ l₂, g.Holds := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  exacts [h₁ g hg, h₂ g hg]

/-- **Excluding a hub arity** (Gonthier's `exclude_arity`): under the hypotheses `CheckHyps`, a
successful check of a script from the free part `pcons_ n`, whose hole goals hold and whose cut
hubcap search entries pass `c2At`, shows that no valid hub has arity `n`. -/
theorem arity_ne_of_check {redp : Part → Bool} {fork : ℕ → List Part × List Part}
    (h : CheckHyps redp fork) {holes : List ScriptGoal} (hholes : ∀ g ∈ holes, g.Holds)
    {c2holes : List (Part × ℕ × ℤ × List C2Dir)}
    (hc2 : ∀ e ∈ c2holes, c2At e.1.size redp (fork e.1.size).1 (fork e.1.size).2 e = true)
    {n : ℕ} {s : Script}
    (hc : checkScript redp fork holes c2holes [] (Part.pcons_ n) (Part.pcons_ n) s = true)
    (G : Hypermap) (x : G.Dart) (hx : ValidHub G x) : G.arity x ≠ n := by
  intro hn
  have hS := checkScript_sound redp fork holes c2holes h.red h.fork_eq h.geo h.mirror hholes hc2
    s _ _ _ hc
    (by simp) (fun _ _ _ hfit => hfit)
  apply hS G x hx
  rw [← hn]
  exact Hypermap.exactFitp_pcons_ (h.geo G hx.1).pentagonal x

open Hypermap in
/-- **Unavoidability from the presentations** (the argument of Gonthier's `unavoidability`): under
the hypotheses `CheckHyps`, if no valid hub has arity in `[5, 11]` and the source rule bounds
`checkDbound1 redp (fork n).1 (pcons_ n) 5` hold for `n ∈ [5, 8]`, then there is no minimal
counterexample. A positive discharge score exists (`exists_dscore_pos`); every edge carries at most
5 units, so its hub has arity below 12 (`arity_lt_of_dscore1_le`), and at least 5 by
pentagonality. -/
theorem not_minimalCounterExample_of_check {redp : Part → Bool} {fork : ℕ → List Part × List Part}
    (h : CheckHyps redp fork)
    (hex : ∀ n, 5 ≤ n → n ≤ 11 → ∀ (G : Hypermap) (x : G.Dart), ValidHub G x → G.arity x ≠ n)
    (hd1 : ∀ n, 5 ≤ n → n ≤ 8 → checkDbound1 redp (fork n).1 (Part.pcons_ n) 5 = true)
    (G : Hypermap) : ¬ G.MinimalCounterExample := by
  intro hG
  obtain ⟨x, hx⟩ := exists_dscore_pos hG.toPlanarPlainCubicConnected
  have hgeo := h.geo G hG
  have hcap : ∀ y : G.Dart, G.dscore1 y ≤ (5 : ℕ) := by
    intro y
    rw [← invFace2_face_face' y, dscore1_face_face_eq rfl]
    set z := G.invFace2 y
    by_cases hn : 5 ≤ G.arity z ∧ G.arity z ≤ 8
    · have hc := hd1 _ hn.1 hn.2
      rw [h.fork_eq] at hc
      exact_mod_cast dbound1_le_of_checkDbound1 _ (h.red G hG z)
        (exactFitp_pcons_ hgeo.pentagonal z) hc
    · have h5 := hgeo.pentagonal z
      have h9 : 9 ≤ G.arity z := by omega
      rw [pickSourceDrules_eq_nil (by
        simp only [Prange.mem, show Prange.pr58.lo = 5 from rfl, show Prange.pr58.hi = 8 from rfl]
        simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        omega)]
      simp [dbound1]
  have hlt := arity_lt_of_dscore1_le hcap hx (d := 12) (by norm_num)
  exact hex (G.arity x) (hgeo.pentagonal x) (by omega) G x ⟨hG, hx⟩ rfl

end MetaMathlibExt.FourColor
