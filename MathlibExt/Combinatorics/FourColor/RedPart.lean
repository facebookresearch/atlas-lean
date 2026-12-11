/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/redpart.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.QuizTree

/-!
# Reducibility check for parts

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`redpart.v`).

`redpart qt p` checks that every second neighbourhood matching the part `p` contains an
occurrence of a quiz stored in the quiz tree `qt`, at a dart adjacent to the hub. The search
walks the part with a zipper (`Zpart`), looks for a quiz matching the top values of the part
ranges, and recurses on the parts obtained by popping one of the matched ranges. Soundness:
in a plain cubic pentagonal map where no quiz of `qt` fits, no dart fits a part accepted by
`redpart qt`.

The search is written over a tree interface (`RedTree`), so that it also runs on bucketed quiz
trees (`toB`), whose leaf lists are sorted by the first test of each stored question; this
variant (`redpartB`) is not in Gonthier's development, and only speeds up the kernel checks.

## Main definitions

* `ZpartLoc`, `Zpart`: zipper locations and zipper parts.
* `RedTree`, `redpartWith`: the tree interface and the search over it.
* `redZpart`: one step of the search.
* `redpart`: the reducibility check for parts.
* `BTree`, `toB`, `redpartB`: bucketed quiz trees and the search on them.

## Main results

* `no_fit_redpart`: in a plain cubic pentagonal map in which no quiz of `qt` fits, no dart fits
  exactly a part accepted by `redpart qt`.
* `no_fit_redpartB`: the same for `redpartB (toB qt)`.

## References

* G. Gonthier, *Formal proof — the four-color theorem*, Notices Amer. Math. Soc. 55 (2008).
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open Prange _root_.MetaMathlibExt.FourColor.Part

/-- **Zipper locations** (Gonthier's `zpart_loc`): `znil` (out of bounds), the hub-side node
cycle `zhub, zhubl, zhubr`, the hat-side node cycle `zhat, zhatl, zhatr`, and the left and
right step chains `zfan0l, …, zfan3l`, `zfan0r, …, zfan3r`. -/
inductive ZpartLoc
  /-- Out of bounds. -/
  | znil
  /-- The hub dart. -/
  | zhub
  /-- The left dart of the hub-side node. -/
  | zhubl
  /-- The right dart of the hub-side node. -/
  | zhubr
  /-- The hat dart. -/
  | zhat
  /-- The left dart of the hat-side node. -/
  | zhatl
  /-- The right dart of the hat-side node. -/
  | zhatr
  /-- Left step chain, position `0`. -/
  | zfan0l
  /-- Left step chain, position `1`. -/
  | zfan1l
  /-- Left step chain, position `2`. -/
  | zfan2l
  /-- Left step chain, position `3`. -/
  | zfan3l
  /-- Right step chain, position `0`. -/
  | zfan0r
  /-- Right step chain, position `1`. -/
  | zfan1r
  /-- Right step chain, position `2`. -/
  | zfan2r
  /-- Right step chain, position `3`. -/
  | zfan3r
  deriving DecidableEq, Repr

/-- **Zipper parts** (Gonthier's `zpart`): a location and a left and right part sector, the left
one reversed, whose concatenation is twice the searched part. -/
inductive Zpart
  /-- The zipper part at location `zi` with sectors `pl` (reversed) and `pr`. -/
  | mk (zi : ZpartLoc) (pl pr : Part)

open ZpartLoc


/-- `shiftPart p1 p2 = cat (take 1 p1) p2`: the first subpart of `p1` prepended to `p2`
(Gonthier's `shift_part`). -/
def shiftPart (p1 p2 : Part) : Part := cat (take 1 p1) p2

/-- The rightmost location of the left step chain of the first subpart of `pr` (Gonthier's
`zfanL`): `zfan0l`, `zfan1l`, `zfan2l`, `zfan3l` for a spoke of arity `5`, `6`, `7`, `8`
(`cons pr55`, `cons6`, `cons7`, `cons8`), and `znil` otherwise. -/
def zfanL : Part → ZpartLoc
  | cons pr55 _ _ => zfan0l
  | cons6 _ _ _ => zfan1l
  | cons7 _ _ _ _ => zfan2l
  | cons8 _ _ _ _ _ => zfan3l
  | _ => znil

/-- The leftmost location of the right step chain of the first subpart of `pl` (Gonthier's
`zfanR`): `zfan0r`, `zfan1r`, `zfan2r`, `zfan3r` for a spoke of arity `5`, `6`, `7`, `8`
(`cons pr55`, `cons6`, `cons7`, `cons8`), and `znil` otherwise. -/
def zfanR : Part → ZpartLoc
  | cons pr55 _ _ => zfan0r
  | cons6 _ _ _ => zfan1r
  | cons7 _ _ _ _ => zfan2r
  | cons8 _ _ _ _ _ => zfan3r
  | _ => znil

/-- `zfanL` assuming that the spoke arity is the top of its range (Gonthier's `zfanLt`): as
`zfanL`, and also `zfan1l` for `cons pr56` and `cons pr66`. -/
def zfanLt : Part → ZpartLoc
  | cons pr55 _ _ => zfan0l
  | cons pr56 _ _ => zfan1l
  | cons pr66 _ _ => zfan1l
  | cons6 _ _ _ => zfan1l
  | cons7 _ _ _ _ => zfan2l
  | cons8 _ _ _ _ _ => zfan3l
  | _ => znil

/-- `zfanR` assuming that the spoke arity is the top of its range (Gonthier's `zfanRt`): as
`zfanR`, and also `zfan1r` for `cons pr56` and `cons pr66`. -/
def zfanRt : Part → ZpartLoc
  | cons pr55 _ _ => zfan0r
  | cons pr56 _ _ => zfan1r
  | cons pr66 _ _ => zfan1r
  | cons6 _ _ _ => zfan1r
  | cons7 _ _ _ _ => zfan2r
  | cons8 _ _ _ _ _ => zfan3r
  | _ => znil

/-- The top value of a range (Gonthier's `topqa`): `qaN` for a range `[M, N]` with `N ≤ 8`, and
`qa9` for an unbounded range. -/
def topqa : Prange → Qarity
  | pr55 => .qa5
  | pr56 | pr66 => .qa6
  | pr57 | pr67 | pr77 => .qa7
  | pr58 | pr68 | pr78 | pr88 => .qa8
  | _ => .qa9

/-- `fitqa r qa` (Gonthier's `fitqa`) holds when `qa ≤ 8` is the top value of the range `r`:
`topqa r = qa` and `r` is bounded. -/
def fitqa : Prange → Qarity → Bool
  | pr55, .qa5 => true
  | pr56, .qa6 | pr66, .qa6 => true
  | pr57, .qa7 | pr67, .qa7 | pr77, .qa7 => true
  | pr58, .qa8 | pr68, .qa8 | pr78, .qa8 | pr88, .qa8 => true
  | _, _ => false

/-- The range of the hub arity (Gonthier's `hub_range`): the singleton `[N, N]` for `qaN` with
`N ≤ 8`, and `pr99` otherwise. -/
def hubRange : Qarity → Prange
  | .qa5 => pr55 | .qa6 => pr66 | .qa7 => pr77 | .qa8 => pr88 | _ => pr99

/-- `qztGetr r t = get1 (topqa r) t` for a `node` tree `t` and a bounded range `r`, and `nil`
otherwise (Gonthier's `qzt_getr`). -/
def qztGetr (r : Prange) : QuizTree → QuizTree
  | .node qt5 qt6 qt7 qt8 =>
    match r with
    | pr55 => qt5
    | pr56 | pr66 => qt6
    | pr57 | pr67 | pr77 => qt7
    | pr58 | pr68 | pr78 | pr88 => qt8
    | _ => .nil
  | _ => .nil

/-- **Quiz tree interface of the search**: a type `T` of trees with the lookups `getr r t`
(the subtree for the top value of the range `r`), `get1 qa t` (the subtree for the arity `qa`),
`truncate t` (the branch of arities below `9`), the nonemptiness test `proper t`, and the leaf
test `leaf ahub redRec p0l p0r zp1 zp2 zp3 t` (a quiz triple stored at `t` fits the three zipper
parts and its ranges pop with `redRec`). The quiz trees themselves are `quizRedTree`. -/
structure RedTree (T : Type) where
  /-- The subtree for the top value of a range. -/
  getr : Prange → T → T
  /-- The subtree for an arity. -/
  get1 : Qarity → T → T
  /-- The branch of arities below `9`. -/
  truncate : T → T
  /-- The tree is not empty. -/
  proper : T → Bool
  /-- The leaf test at three zipper parts. -/
  leaf : Qarity → (Part → Bool) → Part → Part → Zpart → Zpart → Zpart → T → Bool

section RedpartRec

variable {T : Type} (R : RedTree T) (qt : T) (ahub : Qarity) (redRec : Part → Bool)
  (p0l p0r : Part)

/-- **Left shift** (Gonthier's `zshiftl`): the zipper part at location `zi` in the subpart to the
left: the first subpart of `pl` moves onto `pr`; a one-subpart `pl` restarts at `(p0l, p0r)` and
an empty one at `(drop 1 p0l, shiftPart p0l p0r)`. -/
def zshiftl (zi : ZpartLoc) : Zpart → Zpart
  | .mk _ (cons _ _ nil) _ => .mk zi p0l p0r
  | .mk _ (cons6 _ _ nil) _ => .mk zi p0l p0r
  | .mk _ (cons7 _ _ _ nil) _ => .mk zi p0l p0r
  | .mk _ (cons8 _ _ _ _ nil) _ => .mk zi p0l p0r
  | .mk _ (cons s h pl) pr => .mk zi pl (cons s h pr)
  | .mk _ (cons6 h f1 pl) pr => .mk zi pl (cons6 h f1 pr)
  | .mk _ (cons7 h f1 f2 pl) pr => .mk zi pl (cons7 h f1 f2 pr)
  | .mk _ (cons8 h f1 f2 f3 pl) pr => .mk zi pl (cons8 h f1 f2 f3 pr)
  | .mk _ nil _ => .mk zi (drop 1 p0l) (shiftPart p0l p0r)

/-- **Right shift** (Gonthier's `zshiftr`): the zipper part at location `zi` in the subpart to the
right: the first subpart of `pr` moves onto `pl`; a one-subpart `pr` restarts at `(p0l, p0r)` and
an empty one at `(shiftPart p0r p0l, drop 1 p0r)`. -/
def zshiftr (zi : ZpartLoc) : Zpart → Zpart
  | .mk _ _ (cons _ _ nil) => .mk zi p0l p0r
  | .mk _ _ (cons6 _ _ nil) => .mk zi p0l p0r
  | .mk _ _ (cons7 _ _ _ nil) => .mk zi p0l p0r
  | .mk _ _ (cons8 _ _ _ _ nil) => .mk zi p0l p0r
  | .mk _ pl (cons s h pr) => .mk zi (cons s h pl) pr
  | .mk _ pl (cons6 h f1 pr) => .mk zi (cons6 h f1 pl) pr
  | .mk _ pl (cons7 h f1 f2 pr) => .mk zi (cons7 h f1 f2 pl) pr
  | .mk _ pl (cons8 h f1 f2 f3 pr) => .mk zi (cons8 h f1 f2 f3 pl) pr
  | .mk _ _ nil => .mk zi (shiftPart p0r p0l) (drop 1 p0r)

/-- **Zipper range** (Gonthier's `zrange`): the range for the arity of the zipper dart: `pr59`
for `znil`, `hubRange ahub` for `zhub`, and otherwise the spoke, hat or fan range of the first
subpart of `pl` or `pr` that the location names. -/
def zrange : Zpart → Prange
  | .mk znil _ _ => pr59
  | .mk zhub _ _ => hubRange ahub
  | .mk zhubl pl _ => getSpoke pl
  | .mk zhubr _ pr => getSpoke pr
  | .mk zhatl pl _ => getSpoke pl
  | .mk zhat _ pr => getHat pr
  | .mk zhatr _ pr => getSpoke pr
  | .mk zfan0l _ pr => getHat pr
  | .mk zfan1l pl _ => getFan1l pl
  | .mk zfan2l pl _ => getFan2l pl
  | .mk zfan3l pl _ => getFan3l pl
  | .mk zfan0r pl _ => getHat pl
  | .mk zfan1r pl _ => getFan1r pl
  | .mk zfan2r pl _ => getFan2r pl
  | .mk zfan3r pl _ => getFan3r pl

/-- **Left zipper step** (Gonthier's `zstepL`): the zipper part of `qstepL` of the zipper dart,
with location `znil` where the step leaves the covered darts. -/
def zstepL (zp : Zpart) : Zpart :=
  match zp with
  | .mk zhub _ _ => zshiftl p0l p0r zhubl zp
  | .mk zhubl pl pr => .mk zhat pl pr
  | .mk zhubr _ _ => zshiftr p0l p0r zhubr zp
  | .mk zhat _ pr => zshiftr p0l p0r (zfanL pr) zp
  | .mk zhatl pl pr => .mk (zfanR pl) pl pr
  | .mk zhatr pl pr => .mk zhub pl pr
  | .mk zfan0l pl pr => .mk zhatr pl pr
  | .mk zfan1l pl pr => .mk zfan0l pl pr
  | .mk zfan2l pl pr => .mk zfan1l pl pr
  | .mk zfan3l pl pr => .mk zfan2l pl pr
  | .mk _ pl pr => .mk znil pl pr

/-- **Right zipper step** (Gonthier's `zstepR`): the zipper part of `qstepR` of the zipper dart,
with location `znil` where the step leaves the covered darts. -/
def zstepR (zp : Zpart) : Zpart :=
  match zp with
  | .mk zhub _ _ => zshiftr p0l p0r zhubr zp
  | .mk zhubl _ _ => zshiftl p0l p0r zhubl zp
  | .mk zhubr pl pr => .mk zhat pl pr
  | .mk zhat pl pr => .mk (zfanR pl) pl pr
  | .mk zhatl pl pr => .mk zhub pl pr
  | .mk zhatr _ pr => zshiftr p0l p0r (zfanL pr) zp
  | .mk zfan0r _ _ => zshiftl p0l p0r zhatl zp
  | .mk zfan1r pl pr => .mk zfan0r pl pr
  | .mk zfan2r pl pr => .mk zfan1r pl pr
  | .mk zfan3r pl pr => .mk zfan2r pl pr
  | .mk _ pl pr => .mk znil pl pr

/-- `zstepL` assuming that the dart arity is the top of its range (Gonthier's `zstepLt`): as
`zstepL`, with `zfanRt` in place of `zfanR` at `zhatl`. -/
def zstepLt (zp : Zpart) : Zpart :=
  match zp with
  | .mk zhub _ _ => zshiftl p0l p0r zhubl zp
  | .mk zhubl pl pr => .mk zhat pl pr
  | .mk zhubr _ _ => zshiftr p0l p0r zhubr zp
  | .mk zhat _ pr => zshiftr p0l p0r (zfanL pr) zp
  | .mk zhatl pl pr => .mk (zfanRt pl) pl pr
  | .mk zhatr pl pr => .mk zhub pl pr
  | .mk zfan0l pl pr => .mk zhatr pl pr
  | .mk zfan1l pl pr => .mk zfan0l pl pr
  | .mk zfan2l pl pr => .mk zfan1l pl pr
  | .mk zfan3l pl pr => .mk zfan2l pl pr
  | .mk _ pl pr => .mk znil pl pr

/-- `zstepR` assuming that the dart arity is the top of its range (Gonthier's `zstepRt`): as
`zstepR`, with `zfanLt` in place of `zfanL` at `zhatr`. -/
def zstepRt (zp : Zpart) : Zpart :=
  match zp with
  | .mk zhub _ _ => zshiftr p0l p0r zhubr zp
  | .mk zhubl _ _ => zshiftl p0l p0r zhubl zp
  | .mk zhubr pl pr => .mk zhat pl pr
  | .mk zhat pl pr => .mk (zfanR pl) pl pr
  | .mk zhatl pl pr => .mk zhub pl pr
  | .mk zhatr _ pr => zshiftr p0l p0r (zfanLt pr) zp
  | .mk zfan0r _ _ => zshiftl p0l p0r zhatl zp
  | .mk zfan1r pl pr => .mk zfan0r pl pr
  | .mk zfan2r pl pr => .mk zfan1r pl pr
  | .mk zfan3r pl pr => .mk zfan2r pl pr
  | .mk _ pl pr => .mk znil pl pr

/-- **Range pop** (Gonthier's `red_pcons`): for `r = [M, N]` with `M < N ≤ 8`,
`redRec (take ahub (cat (pc [M, N - 1] pr) p0r))`; `true` for every other range. -/
def redPcons (pc : Prange → Part → Part) (r : Prange) (pr : Part) : Bool :=
  let rpc (r' : Prange) := redRec (take ahub.toNat (cat (pc r' pr) p0r))
  match r with
  | pr56 => rpc pr55
  | pr57 => rpc pr56
  | pr58 => rpc pr57
  | pr67 => rpc pr66
  | pr68 => rpc pr67
  | pr78 => rpc pr77
  | _ => true

/-- `redPcons` on the spoke range of the first subpart of `pr` (`true` if it is fixed). -/
def redPoprSpoke : Part → Bool
  | cons s h p => redPcons ahub redRec p0r (fun r => cons r h) s p
  | _ => true

/-- `redPcons` on the hat range of the first subpart of `pr` (`true` for `nil`). -/
def redPoprHat : Part → Bool
  | cons s h p => redPcons ahub redRec p0r (cons s) h p
  | cons6 h f1 p => redPcons ahub redRec p0r (fun r => cons6 r f1) h p
  | cons7 h f1 f2 p => redPcons ahub redRec p0r (fun r => cons7 r f1 f2) h p
  | cons8 h f1 f2 f3 p => redPcons ahub redRec p0r (fun r => cons8 r f1 f2 f3) h p
  | _ => true

/-- `redPcons` on the spoke range of the first subpart of `pl`, padded after `pr`. -/
def redPoplSpoke (pl pr : Part) : Bool :=
  match pl with
  | cons s h _ => redPcons ahub redRec p0r (fun r => cons r h) s pr
  | _ => true

/-- `redPcons` on the hat range of the first subpart of `pl`, padded after `pr`. -/
def redPoplHat (pl pr : Part) : Bool :=
  match pl with
  | cons s h _ => redPcons ahub redRec p0r (fun r => cons s r) h pr
  | cons6 h f1 _ => redPcons ahub redRec p0r (fun r => cons6 r f1) h pr
  | cons7 h f1 f2 _ => redPcons ahub redRec p0r (fun r => cons7 r f1 f2) h pr
  | cons8 h f1 f2 f3 _ => redPcons ahub redRec p0r (fun r => cons8 r f1 f2 f3) h pr
  | _ => true

/-- `redPcons` on the first fan range, counted clockwise, of the first subpart of `pl`. -/
def redPoplFan1l (pl pr : Part) : Bool :=
  match pl with
  | cons6 h f1 _ => redPcons ahub redRec p0r (fun r => cons6 h r) f1 pr
  | cons7 h f1 f2 _ => redPcons ahub redRec p0r (fun r => cons7 h f1 r) f2 pr
  | cons8 h f1 f2 f3 _ => redPcons ahub redRec p0r (fun r => cons8 h f1 f2 r) f3 pr
  | _ => true

/-- `redPcons` on the second fan range, counted clockwise, of the first subpart of `pl`. -/
def redPoplFan2l (pl pr : Part) : Bool :=
  match pl with
  | cons7 h f1 f2 _ => redPcons ahub redRec p0r (fun r => cons7 h r f2) f1 pr
  | cons8 h f1 f2 f3 _ => redPcons ahub redRec p0r (fun r => cons8 h f1 r f3) f2 pr
  | _ => true

/-- `redPcons` on the third fan range, counted clockwise, of the first subpart of `pl`. -/
def redPoplFan3l (pl pr : Part) : Bool :=
  match pl with
  | cons8 h f1 f2 f3 _ => redPcons ahub redRec p0r (fun r => cons8 h r f2 f3) f1 pr
  | _ => true

/-- `redPcons` on the first fan range, counted counterclockwise, of the first subpart of
`pl`. -/
def redPoplFan1r (pl pr : Part) : Bool :=
  match pl with
  | cons6 h f1 _ => redPcons ahub redRec p0r (fun r => cons6 h r) f1 pr
  | cons7 h f1 f2 _ => redPcons ahub redRec p0r (fun r => cons7 h r f2) f1 pr
  | cons8 h f1 f2 f3 _ => redPcons ahub redRec p0r (fun r => cons8 h r f2 f3) f1 pr
  | _ => true

/-- `redPcons` on the second fan range, counted counterclockwise, of the first subpart of
`pl`. -/
def redPoplFan2r (pl pr : Part) : Bool :=
  match pl with
  | cons7 h f1 f2 _ => redPcons ahub redRec p0r (fun r => cons7 h f1 r) f2 pr
  | cons8 h f1 f2 f3 _ => redPcons ahub redRec p0r (fun r => cons8 h f1 r f3) f2 pr
  | _ => true

/-- `redPcons` on the third fan range, counted counterclockwise, of the first subpart of
`pl`. -/
def redPoplFan3r (pl pr : Part) : Bool :=
  match pl with
  | cons8 h f1 f2 f3 _ => redPcons ahub redRec p0r (fun r => cons8 h f1 f2 r) f3 pr
  | _ => true

/-- **Zipper pop** (Gonthier's `red_pop`): the `redPcons` test of the range `zrange zp`, read
off the sector that holds it; `true` for `znil` and `zhub`. -/
def redPop : Zpart → Bool
  | .mk zhubl pl pr => redPoplSpoke ahub redRec p0r pl pr
  | .mk zhubr _ pr => redPoprSpoke ahub redRec p0r pr
  | .mk zhatl pl pr => redPoplSpoke ahub redRec p0r pl pr
  | .mk zhat _ pr => redPoprHat ahub redRec p0r pr
  | .mk zhatr _ pr => redPoprSpoke ahub redRec p0r pr
  | .mk zfan0l _ pr => redPoprHat ahub redRec p0r pr
  | .mk zfan1l pl pr => redPoplFan1l ahub redRec p0r pl pr
  | .mk zfan2l pl pr => redPoplFan2l ahub redRec p0r pl pr
  | .mk zfan3l pl pr => redPoplFan3l ahub redRec p0r pl pr
  | .mk zfan0r pl pr => redPoplHat ahub redRec p0r pl pr
  | .mk zfan1r pl pr => redPoplFan1r ahub redRec p0r pl pr
  | .mk zfan2r pl pr => redPoplFan2r ahub redRec p0r pl pr
  | .mk zfan3r pl pr => redPoplFan3r ahub redRec p0r pl pr
  | _ => true

/-- **Question fit at the top of the ranges** (Gonthier's `fitqzp`): every arity stored in `q`
is `fitqa` of the range of the corresponding zipper part of the walk of `q` from `zp`. -/
def fitqzp (zp : Zpart) : Question → Bool
  | .ask0 => true
  | .ask1 qa => fitqa (zrange ahub zp) qa
  | .askL qa ql => if fitqa (zrange ahub zp) qa then fitqzp (zstepLt p0l p0r zp) ql else false
  | .askR qa qr => if fitqa (zrange ahub zp) qa then fitqzp (zstepRt p0l p0r zp) qr else false
  | .askLR qa ql qr =>
    if fitqa (zrange ahub zp) qa then
      if fitqzp (zstepL p0l p0r zp) ql then fitqzp (zstepR p0l p0r zp) qr else false
    else false
  | .askLL qa ql =>
    let zpl := zstepL p0l p0r zp
    if fitqa (zrange ahub zpl) qa then fitqzp (zstepL p0l p0r zpl) ql else false
  | .askRR qa qr =>
    let zpr := zstepR p0l p0r zp
    if fitqa (zrange ahub zpr) qa then fitqzp (zstepR p0l p0r zpr) qr else false

/-- **Pops along a question** (Gonthier's `red_popqzp`): `redPop` holds at every zipper part
whose range is tested by the walk of `q` from `zp`. -/
def redPopqzp (zp : Zpart) : Question → Bool
  | .ask0 => true
  | .ask1 _ => redPop ahub redRec p0r zp
  | .askL _ ql => redPop ahub redRec p0r zp && redPopqzp (zstepLt p0l p0r zp) ql
  | .askR _ qr => redPop ahub redRec p0r zp && redPopqzp (zstepRt p0l p0r zp) qr
  | .askLR _ ql qr =>
    redPop ahub redRec p0r zp && redPopqzp (zstepL p0l p0r zp) ql &&
      redPopqzp (zstepR p0l p0r zp) qr
  | .askLL _ ql =>
    let zpl := zstepL p0l p0r zp
    redPop ahub redRec p0r zpl && redPopqzp (zstepL p0l p0r zpl) ql
  | .askRR _ qr =>
    let zpr := zstepR p0l p0r zp
    redPop ahub redRec p0r zpr && redPopqzp (zstepR p0l p0r zpr) qr

/-- **Leaf test** (Gonthier's `red_qzt_leaf`): some triple `(q1, q2, q3)` of the leaf list
satisfies `fitqzp zp_i q_i` for all `i`, and the first such triple satisfies `redPopqzp zp_i q_i`
for all `i`. -/
def redQztLeaf (zp1 zp2 zp3 : Zpart) : QuizTree → Bool
  | .leaf q1 q2 q3 qtl' =>
    if fitqzp ahub p0l p0r zp3 q3 then
      if fitqzp ahub p0l p0r zp2 q2 then
        if fitqzp ahub p0l p0r zp1 q1 then
          redPopqzp ahub redRec p0l p0r zp1 q1 && redPopqzp ahub redRec p0l p0r zp2 q2 &&
            redPopqzp ahub redRec p0l p0r zp3 q3
        else redQztLeaf zp1 zp2 zp3 qtl'
      else redQztLeaf zp1 zp2 zp3 qtl'
    else redQztLeaf zp1 zp2 zp3 qtl'
  | _ => false

/-- **One search step** (the body of Gonthier's `red_zpart_rec`): with `zp = mk _ pl pr` and
`zp' = zshiftr zhub zp`, look up the quizzes indexed by the top values of the spoke, hat and fan
ranges of the triangles around the first subpart of `pr` in the tree `qt` of the interface `R`,
and when the leaf test `R.leaf` finds one that fits, require `redPcons` to succeed on each range
it tested. -/
def redZpartStep (zp : Zpart) : Bool :=
  let zp' := zshiftr p0l p0r zhub zp
  match zp, zp' with
  | .mk _ pl pr, .mk _ pl' pr' =>
  let leaf := R.leaf ahub redRec p0l p0r
  let poprS := redPoprSpoke ahub redRec p0r
  let poprH := redPoprHat ahub redRec p0r
  let poplS := redPoplSpoke ahub redRec p0r
  let s := getSpoke pr
  let sqt := R.getr s (R.truncate qt)
  if R.proper sqt then
    let sl := getSpoke pl
    if leaf (.mk zhubr pl' pr') (zshiftl p0l p0r zhubl zp) (.mk zhat pl pr)
        (R.getr s (R.getr sl (R.get1 ahub qt))) then
      poprS pr && poplS pl pr
    else if leaf (.mk (zfanLt pr) pl' pr') zp (.mk (zfanRt pl) pl pr)
        (R.getr (getHat pr) (R.getr sl sqt)) then
      poprH pr && poplS pl pr && poprS pr
    else
    let zpnil := Zpart.mk znil pl' pr'
    let f1r := redPoplFan1r ahub redRec p0r
    let f2r := redPoplFan2r ahub redRec p0r
    let f3r := redPoplFan3r ahub redRec p0r
    match pr with
    | cons pr55 h _ =>
      if leaf (.mk zhatr pl' pr') (.mk zhatl pl pr) zpnil (R.getr (getHat pr') (R.getr h sqt))
      then poprH pr' && poprH pr else false
    | cons6 h f1 _ =>
      if leaf (.mk zfan0l pl' pr') (.mk zhatl pl pr) zpnil (R.getr f1 (R.getr h sqt))
      then f1r pl' pr' && poprH pr else
      if leaf (.mk zhatr pl' pr') (.mk zfan0r pl' pr') zpnil
          (R.getr (getHat pr') (R.getr f1 sqt))
      then poprH pr' && f1r pl' pr' else false
    | cons7 h f1 f2 _ =>
      if leaf (.mk zfan1l pl' pr') (.mk zhatl pl pr) zpnil (R.getr f1 (R.getr h sqt))
      then f1r pl' pr' && poprH pr else
      if leaf (.mk zfan0l pl' pr') (.mk zfan0r pl' pr') zpnil (R.getr f2 (R.getr f1 sqt))
      then f2r pl' pr' && f1r pl' pr' else
      if leaf (.mk zhatr pl' pr') (.mk zfan1r pl' pr') zpnil
          (R.getr (getHat pr') (R.getr f2 sqt))
      then poprH pr' && f2r pl' pr' else false
    | cons8 h f1 f2 f3 _ =>
      if leaf (.mk zfan2l pl' pr') (.mk zhatl pl pr) zpnil (R.getr f1 (R.getr h sqt))
      then f1r pl' pr' && poprH pr else
      if leaf (.mk zfan1l pl' pr') (.mk zfan0r pl' pr') zpnil (R.getr f2 (R.getr f1 sqt))
      then f2r pl' pr' && f1r pl' pr' else
      if leaf (.mk zfan0l pl' pr') (.mk zfan1r pl' pr') zpnil (R.getr f3 (R.getr f2 sqt))
      then f3r pl' pr' && f2r pl' pr' else
      if leaf (.mk zhatr pl' pr') (.mk zfan2r pl' pr') zpnil
          (R.getr (getHat pr') (R.getr f3 sqt))
      then poprH pr' && f3r pl' pr' else false
    | _ => false
  else false

/-- `redZpartRec zp d` (Gonthier's `red_zpart_rec`): `redZpartStep` succeeds at one of the
first `d` right shifts `zshiftr zhub` of `zp`. -/
def redZpartRec : Zpart → Nat → Bool
  | _, 0 => false
  | zp, d + 1 =>
    if redZpartStep R qt ahub redRec p0l p0r zp then true
    else redZpartRec (zshiftr p0l p0r zhub zp) d

/-- **Search step** (Gonthier's `red_zpart`):
`redZpartRec (mk zhub (drop 1 p0l) (shiftPart p0l p0r)) ahub`. -/
def redZpart : Bool :=
  redZpartRec R qt ahub redRec p0l p0r (.mk zhub (drop 1 p0l) (shiftPart p0l p0r)) ahub.toNat

end RedpartRec

/-- The recursion of `redpartWith` (Gonthier's local `loop`): `false` at depth `0`, and
`redZpart R qt ahub (redpartLoop R qt ahub d) (rev p) p` at depth `d + 1`. -/
def redpartLoop {T : Type} (R : RedTree T) (qt : T) (ahub : Qarity) : Nat → Part → Bool
  | 0, _ => false
  | d + 1, p' => redZpart R qt ahub (redpartLoop R qt ahub d) (rev p') p'

/-- **Part reducibility check over a tree interface**: the size `n` of `p` is a `Qarity` and
`redpartLoop R qt (qarityOfNat n) (12 * n) p` holds. -/
def redpartWith {T : Type} (R : RedTree T) (qt : T) (p : Part) : Bool :=
  let nhub := p.size
  let ahub := qarityOfNat nhub
  Nat.beq nhub ahub.toNat && redpartLoop R qt ahub (nhub * 12) p

/-- The quiz trees as a `RedTree`: `getr = qztGetr`, `get1 qa t = t.get1 qa`,
`truncate = QuizTree.truncate`, `proper = QuizTree.proper` and `leaf = redQztLeaf`. -/
def quizRedTree : RedTree QuizTree where
  getr := qztGetr
  get1 qa t := t.get1 qa
  truncate := QuizTree.truncate
  proper := QuizTree.proper
  leaf := redQztLeaf

/-- **Part reducibility check** (Gonthier's `redpart`): `redpartWith quizRedTree qt p`, that is,
the size `n` of `p` is a `Qarity` and the search succeeds at depth `12 * n` on the quiz tree
`qt`. -/
def redpart (qt : QuizTree) (p : Part) : Bool := redpartWith quizRedTree qt p

/-! ### The bucketed search

The leaf lists of a quiz tree are scanned at every triangle of the search, and most of their
triples fail on the first range they test. `toB` sorts each leaf list into buckets by the first
test of its three questions (`questionKey`), keeping the order of the list in each bucket, and
`redQztLeafB` visits only the buckets whose keys match the zipper parts. `redpartB` is the
search on these bucketed trees; any stored triple that fits and pops makes the leaf test succeed.
-/

/-- **Question keys**: the first test of a question as a number: `0` for `ask0`, `N` when it
tests the arity `N ≤ 8` at the current dart (`ask1`, `askL`, `askR`, `askLR`), `10 + N` and
`20 + N` when it tests `N ≤ 8` after a left or right step (`askLL`, `askRR`), and `none` when the
tested arity exceeds `8` (the test always fails). -/
def questionKey : Question → Option ℕ
  | .ask0 => some 0
  | .ask1 qa | .askL qa _ | .askR qa _ | .askLR qa _ _ =>
    if qa.toNat ≤ 8 then some qa.toNat else none
  | .askLL qa _ => if qa.toNat ≤ 8 then some (10 + qa.toNat) else none
  | .askRR qa _ => if qa.toNat ≤ 8 then some (20 + qa.toNat) else none

/-- The possible question keys: `[0, 5, 6, 7, 8, 15, 16, 17, 18, 25, 26, 27, 28]`. -/
def allQuestionKeys : List ℕ := [0, 5, 6, 7, 8, 15, 16, 17, 18, 25, 26, 27, 28]

/-- `groupByKey f g l`: for each key `k` of `allQuestionKeys` such that the sublist `c` of the
elements `a` of `l` with `f a = some k` is not empty, the pair `(k, g c)`. -/
def groupByKey {α β : Type} (f : α → Option ℕ) (g : List α → β) (l : List α) : List (ℕ × β) :=
  allQuestionKeys.filterMap fun k =>
    let c := l.filter fun a => f a == some k
    if c.isEmpty then none else some (k, g c)

/-- A stored quiz triple `(q1, q2, q3)`. -/
abbrev QuizTriple := Question × Question × Question

/-- Buckets of triples by the key of `q1`. -/
abbrev QuizBuckets1 := List (ℕ × List QuizTriple)

instance : DecidableEq QuizBuckets1 := inferInstanceAs (DecidableEq (List (ℕ × List QuizTriple)))

/-- Buckets of triples by the key of `q2`, then of `q1`. -/
abbrev QuizBuckets2 := List (ℕ × QuizBuckets1)

instance : DecidableEq QuizBuckets2 := inferInstanceAs (DecidableEq (List (ℕ × QuizBuckets1)))

/-- **Buckets of a leaf list**: triples grouped by the key of `q3`, then of `q2`, then of `q1`. -/
abbrev QuizBuckets := List (ℕ × QuizBuckets2)

instance : DecidableEq QuizBuckets := inferInstanceAs (DecidableEq (List (ℕ × QuizBuckets2)))

/-- The triples of a leaf list, in order: `(q1, q2, q3) :: chainList t` for `leaf q1 q2 q3 t`,
and `[]` for any other tree. -/
def chainList : QuizTree → List QuizTriple
  | .leaf q1 q2 q3 t => (q1, q2, q3) :: chainList t
  | _ => []

/-- **Bucketing** a list of triples:
`groupByKey (key q3) (groupByKey (key q2) (groupByKey (key q1) id))`. -/
def bucketize (l : List QuizTriple) : QuizBuckets :=
  groupByKey (fun t => questionKey t.2.2)
    (groupByKey (fun t => questionKey t.2.1) (groupByKey (fun t => questionKey t.1) id)) l

/-- **Bucketed quiz trees**: the shape of a `QuizTree`, with each leaf list replaced by its
buckets (`chain`). -/
inductive BTree
  /-- The empty tree. -/
  | nil
  /-- The buckets of a leaf list. -/
  | chain (b : QuizBuckets)
  /-- A node branching on the arities `5`, `6`, `7` and `8`. -/
  | node (t5 t6 t7 t8 : BTree)
  /-- The top node: arities below `9`, then `9`, `10` and `11`. -/
  | hubNode (t58 t9 t10 t11 : BTree)
  deriving DecidableEq, Repr


/-- The bucketed tree of a quiz tree: `toB` maps `nil`, `node` and `hubNode` to themselves and a
leaf list `t` to `chain (bucketize (chainList t))`. -/
def toB : QuizTree → BTree
  | .nil => .nil
  | .leaf q1 q2 q3 t => .chain (bucketize (chainList (.leaf q1 q2 q3 t)))
  | .node a b c d => .node (toB a) (toB b) (toB c) (toB d)
  | .hubNode a b c d => .hubNode (toB a) (toB b) (toB c) (toB d)

namespace BTree

/-- `proper t` holds when `t ≠ nil`. -/
def proper : BTree → Bool
  | nil => false
  | _ => true

/-- `get1 qa t`: the subtree of `t` for the arity `qa`, as `QuizTree.get1`. -/
def get1 (qa : Qarity) : BTree → BTree
  | node t5 t6 t7 t8 =>
    match qa with
    | .qa5 => t5 | .qa6 => t6 | .qa7 => t7 | .qa8 => t8 | _ => nil
  | hubNode t58 t9 t10 t11 =>
    match qa with
    | .qa9 => t9 | .qa10 => t10 | .qa11 => t11 | _ => get1 qa t58
  | _ => nil

/-- `truncate t`: the `t58` branch of a top `hubNode` whose `t58` is a `node`; `t` otherwise. -/
def truncate : BTree → BTree
  | hubNode (node t5 t6 t7 t8) _ _ _ => node t5 t6 t7 t8
  | t => t

/-- `getr r t`: the subtree of a `node` for the top value of the bounded range `r`, as
`qztGetr`; `nil` otherwise. -/
def getr (r : Prange) : BTree → BTree
  | node t5 t6 t7 t8 =>
    match r with
    | pr55 => t5
    | pr56 | pr66 => t6
    | pr57 | pr67 | pr77 => t7
    | pr58 | pr68 | pr78 | pr88 => t8
    | _ => nil
  | _ => nil

end BTree

section RedpartB

variable (ahub : Qarity) (redRec : Part → Bool) (p0l p0r : Part)

/-- The keys a zipper part admits: `(top₀, top_L, top_R)`, the top values (as numbers) of the
ranges of `zp`, of `zstepL zp` and of `zstepR zp`. -/
def zpartTops (zp : Zpart) : ℕ × ℕ × ℕ :=
  ((topqa (zrange ahub zp)).toNat, (topqa (zrange ahub (zstepL p0l p0r zp))).toNat,
    (topqa (zrange ahub (zstepR p0l p0r zp))).toNat)

/-- A key `k` matches the tops `t` of a zipper part when `k = 0`, `k = t.1`, `k = 10 + t.2.1` or
`k = 20 + t.2.2`. -/
def keyMatches (t : ℕ × ℕ × ℕ) (k : ℕ) : Bool :=
  k == 0 || k == t.1 || k == 10 + t.2.1 || k == 20 + t.2.2

/-- The test of one stored triple: the three questions fit the top values of the zipper ranges
(`fitqzp`) and all their tested ranges pop (`redPopqzp`). -/
def testTriple (zp1 zp2 zp3 : Zpart) (t : QuizTriple) : Bool :=
  fitqzp ahub p0l p0r zp3 t.2.2 && fitqzp ahub p0l p0r zp2 t.2.1 && fitqzp ahub p0l p0r zp1 t.1 &&
    (redPopqzp ahub redRec p0l p0r zp1 t.1 && redPopqzp ahub redRec p0l p0r zp2 t.2.1 &&
      redPopqzp ahub redRec p0l p0r zp3 t.2.2)

/-- **Bucketed leaf test**: some triple of a bucket whose three keys match the tops of `zp3`,
`zp2` and `zp1` passes `testTriple`; `false` for a tree that is not a `chain`. -/
def redQztLeafB (zp1 zp2 zp3 : Zpart) : BTree → Bool
  | .chain b =>
    let t3 := zpartTops ahub p0l p0r zp3
    let t2 := zpartTops ahub p0l p0r zp2
    let t1 := zpartTops ahub p0l p0r zp1
    b.any fun e3 => keyMatches t3 e3.1 && e3.2.any fun e2 => keyMatches t2 e2.1 &&
      e2.2.any fun e1 => keyMatches t1 e1.1 && e1.2.any (testTriple ahub redRec p0l p0r zp1 zp2 zp3)
  | _ => false

end RedpartB

/-- The bucketed trees as a `RedTree`: the `BTree` lookups and `leaf = redQztLeafB`. -/
def bRedTree : RedTree BTree where
  getr := BTree.getr
  get1 := BTree.get1
  truncate := BTree.truncate
  proper := BTree.proper
  leaf := redQztLeafB

/-- **Bucketed part reducibility check**: `redpartWith bRedTree bt p`. -/
def redpartB (bt : BTree) (p : Part) : Bool := redpartWith bRedTree bt p

/-! ### Soundness -/

set_option hygiene false in
/-- Normalize darts of a plain cubic map with `hG : G.PlainCubicPentagonal` in scope. -/
local macro "zgeo" : tactic => `(tactic| simp only [hG.edge_edge, hG.node_eq,
  hG.face_edge_face_edge_face, Hypermap.qstepL, Hypermap.qstepR, Function.iterate_succ_apply',
  Function.iterate_zero_apply, Function.comp_apply, arity_face] at *)

set_option hygiene false in
/-- Goal-only variant of `zgeo`. -/
local macro "zgeo_goal" : tactic => `(tactic| simp only [hG.edge_edge, hG.node_eq,
  hG.face_edge_face_edge_face, Hypermap.qstepL, Hypermap.qstepR, Function.iterate_succ_apply',
  Function.iterate_zero_apply, Function.comp_apply, arity_face, locDart])


namespace Hypermap

variable {G : Hypermap}

/-! #### Plain cubic identities -/

lemma PlainCubicPentagonal.edge_edge (hG : G.PlainCubicPentagonal) (x : G.Dart) :
    G.edge (G.edge x) = x :=
  hG.plain.edge_edge x

lemma PlainCubicPentagonal.node_eq (hG : G.PlainCubicPentagonal) (x : G.Dart) :
    G.node x = G.face (G.edge (G.face (G.edge x))) := by
  rw [← hG.cubic.node_node, ← hG.cubic.node_node, hG.cubic.node_node_node]

lemma PlainCubicPentagonal.face_edge_face_edge_face (hG : G.PlainCubicPentagonal)
    (x : G.Dart) : G.face (G.edge (G.face (G.edge (G.face x)))) = G.edge x := by
  rw [← hG.node_eq, hG.plain.node_face]

lemma edge_node_eq_of_arity {z : G.Dart} {a : ℕ} (h : G.arity z = a + 1) :
    G.edge (G.node z) = G.face^[a] z := by
  conv_lhs => rw [← face_iterate_arity z, h, Function.iterate_succ_apply', edge_node_face]

lemma iterate_edge_node_face (k : ℕ) (w : G.Dart) :
    (G.edge ∘ G.node)^[k] (G.face^[k] w) = w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', Function.comp_apply,
      edge_node_face, ih]

lemma iterate_edge_node_of_arity {z : G.Dart} {a k : ℕ} (h : G.arity z = a + k) :
    (G.edge ∘ G.node)^[k] z = G.face^[a] z := by
  conv_lhs => rw [← face_iterate_arity z, h, Nat.add_comm, Function.iterate_add_apply,
    iterate_edge_node_face]

variable (G) in
/-- **Zipper origin** (Gonthier's `zorg`): the hub dart `face^[pl.size] x0` that is the
reference dart of the subpart just after the left sector `pl`. -/
def zorg (x0 : G.Dart) (pl : Part) : G.Dart := G.face^[pl.size] x0

variable (G) in
/-- **Zipper moves** (Gonthier's `zmove`): the dart at location `zi` from the reference dart
`x`: `x` for `znil` and `zhub`, `node x` and `node² x` for `zhubl` and `zhubr`,
`node (edge (node² x))`, `edge (node² x)` and `face (node² x)` for `zhat`, `zhatl` and `zhatr`,
`face (edge ((edge ∘ node)^[k + 2] (node x)))` for `zfankl` and
`edge (face^[k + 2] (node x))` for `zfankr`. -/
def zmove (zi : ZpartLoc) (x : G.Dart) : G.Dart :=
  match zi with
  | znil => x
  | zhub => x
  | zhubl => G.node x
  | zhubr => G.node (G.node x)
  | zhat => G.node (G.edge (G.node (G.node x)))
  | zhatl => G.edge (G.node (G.node x))
  | zhatr => G.face (G.node (G.node x))
  | zfan0l => G.face (G.edge ((G.edge ∘ G.node)^[2] (G.node x)))
  | zfan1l => G.face (G.edge ((G.edge ∘ G.node)^[3] (G.node x)))
  | zfan2l => G.face (G.edge ((G.edge ∘ G.node)^[4] (G.node x)))
  | zfan3l => G.face (G.edge ((G.edge ∘ G.node)^[5] (G.node x)))
  | zfan0r => G.edge (G.face^[2] (G.node x))
  | zfan1r => G.edge (G.face^[3] (G.node x))
  | zfan2r => G.edge (G.face^[4] (G.node x))
  | zfan3r => G.edge (G.face^[5] (G.node x))

variable (G) in
/-- **Zipper dart** (Gonthier's `zdart`): `zdart x0 (mk zi pl pr) = zmove zi (zorg x0 pl)`. -/
def zdart (x0 : G.Dart) : Zpart → G.Dart
  | .mk zi pl _ => G.zmove zi (G.zorg x0 pl)

end Hypermap

/-- A zipper part is **proper** (Gonthier's `zproper`) when its location is not `znil`. -/
def Zpart.proper : Zpart → Bool
  | .mk znil _ _ => false
  | _ => true

/-- **Valid sectors** (Gonthier's `zvalid`): `catrev pl pr = cat p0r p0r`. -/
def ZValid (p0r pl pr : Part) : Prop := catrev pl pr = cat p0r p0r

/-- A zipper part is **valid** (Gonthier's `zpvalid`) when its sectors are: `ZValid p0r pl pr`
for `mk _ pl pr`. -/
def Zpart.Valid (p0r : Part) : Zpart → Prop
  | .mk _ pl pr => ZValid p0r pl pr

namespace Hypermap

variable {G : Hypermap}

variable (G) in
/-- **Zipper fit** (Gonthier's `zpfit`): if `zp` is proper, then `zdart x0 zp = x`. -/
def ZPfit (x0 x : G.Dart) (zp : Zpart) : Prop := zp.proper = true → G.zdart x0 zp = x

section Zipper

variable {p0l p0r : Part} {x0 : G.Dart}

lemma zValid_init (hl : p0l = rev p0r) : ZValid p0r p0l p0r := by
  rw [ZValid, catrev_eq, hl, rev_rev]

lemma zValid_fit (hfit : G.ExactFitp x0 p0r) {pl pr : Part} (hv : ZValid p0r pl pr) :
    G.fitp x0 (catrev pl pr) := by
  rw [hv, fitp_cat]
  refine ⟨hfit.2, ?_⟩
  rw [← hfit.1, face_iterate_arity]
  exact hfit.2

lemma fitp_zorg (hfit : G.ExactFitp x0 p0r) {pl pr : Part} (hv : ZValid p0r pl pr) :
    G.fitp (G.zorg x0 pl) pr :=
  ((fitp_catrev _ _ _).1 (zValid_fit hfit hv)).2

lemma catrev_drop_take (pl pr : Part) : catrev pl pr = catrev (drop 1 pl) (cat (take 1 pl) pr) := by
  cases pl <;> rfl

lemma fitp_zorg_drop (hfit : G.ExactFitp x0 p0r) {pl pr : Part} (hv : ZValid p0r pl pr) :
    G.fitp (G.zorg x0 (drop 1 pl)) (cat (take 1 pl) pr) :=
  fitp_zorg hfit ((catrev_drop_take pl pr).symm.trans hv)

lemma mem_pr55_eq {n : ℕ} (h : pr55.mem n = true) : n = 5 := by
  rw [Prange.mem_iff] at h; simp only [Prange.lo, Prange.hi] at h; omega

lemma mem_pr66_eq {n : ℕ} (h : pr66.mem n = true) : n = 6 := by
  rw [Prange.mem_iff] at h; simp only [Prange.lo, Prange.hi] at h; omega

lemma mem_pr77_eq {n : ℕ} (h : pr77.mem n = true) : n = 7 := by
  rw [Prange.mem_iff] at h; simp only [Prange.lo, Prange.hi] at h; omega

lemma mem_pr88_eq {n : ℕ} (h : pr88.mem n = true) : n = 8 := by
  rw [Prange.mem_iff] at h; simp only [Prange.lo, Prange.hi] at h; omega

/-- Gonthier's `zrange_dart`: the arity of the dart of a valid zipper part lies in its range. -/
lemma zrange_dart (hG : G.PlainCubicPentagonal) {ahub : Qarity}
    (hx0 : G.arity x0 = ahub.toNat) (hfit : G.ExactFitp x0 p0r) {zi : ZpartLoc}
    {pl pr : Part} (hv : ZValid p0r pl pr) :
    (zrange ahub (.mk zi pl pr)).mem (G.arity (G.zdart x0 (.mk zi pl pr))) = true := by
  have h59 := mem_pr59 hG.pentagonal
  have hr := fitp_zorg hfit hv
  have hl := fitp_zorg_drop hfit hv
  cases zi
  case znil => exact h59 _
  case zhub =>
    simp only [zrange, zdart, zmove, zorg, arity_face_iterate, hx0]
    cases ahub <;> rfl
  case zhubr | zhat | zhatr | zfan0l =>
    rcases pr with _ | ⟨s, h, pr⟩ | ⟨h, f1, pr⟩ | ⟨h, f1, f2, pr⟩ | ⟨h, f1, f2, f3, pr⟩ <;>
    simp only [zrange, getSpoke, getHat, nextHat, zdart, zmove, fitp, locDart, hG.edge_edge,
      hG.node_eq, hG.face_edge_face_edge_face, Function.iterate_succ_apply',
      Function.iterate_zero_apply, Function.comp_apply, arity_face] at hr ⊢ <;>
    first | exact h59 _ | tauto
  case zhubl | zhatl | zfan0r =>
    rw [← arity_face]
    rcases pl with _ | ⟨s, h, pl⟩ | ⟨h, f1, pl⟩ | ⟨h, f1, f2, pl⟩ | ⟨h, f1, f2, f3, pl⟩ <;>
    simp only [zrange, getSpoke, getHat, nextHat, zdart, zmove, zorg, Part.size, Part.drop,
      Part.take, Part.cat, fitp, locDart, hG.edge_edge, hG.node_eq,
      hG.face_edge_face_edge_face, Function.iterate_succ_apply', Function.iterate_zero_apply,
      arity_face] at hl ⊢ <;>
    first | exact h59 _ | tauto
  case zfan1r | zfan2r | zfan3r =>
    rcases pl with _ | ⟨s, h, pl⟩ | ⟨h, f1, pl⟩ | ⟨h, f1, f2, pl⟩ | ⟨h, f1, f2, f3, pl⟩ <;>
    simp only [zrange, getFan1r, getFan2r, getFan3r, Part.drop, Part.take, Part.cat, fitp,
      locDart, zorg] at hl ⊢ <;>
    first
    | exact h59 _
    | (simp only [zdart, zmove, zorg, Part.size, Function.iterate_succ_apply' _ (Part.size _),
        hG.plain.node_face]; tauto)
  case zfan1l | zfan2l | zfan3l =>
    rcases pl with _ | ⟨s, h, pl⟩ | ⟨h, f1, pl⟩ | ⟨h, f1, f2, pl⟩ | ⟨h, f1, f2, f3, pl⟩ <;>
    simp only [zrange, getFan1l, getFan2l, getFan3l, Part.drop, Part.take, Part.cat, fitp,
      locDart, zorg] at hl ⊢ <;>
    first
    | exact h59 _
    | (have hs := hl.1
       first
       | have ha := mem_pr66_eq hs
       | have ha := mem_pr77_eq hs
       | have ha := mem_pr88_eq hs
       simp only [zdart, zmove, zorg, Part.size, Function.iterate_succ_apply' _ (Part.size _),
         hG.plain.node_face]
       first
       | rw [iterate_edge_node_of_arity (a := 3) (by rw [ha]), arity_face]; tauto
       | rw [iterate_edge_node_of_arity (a := 4) (by rw [ha]), arity_face]; tauto
       | rw [iterate_edge_node_of_arity (a := 5) (by rw [ha]), arity_face]; tauto)

lemma zValid_size {pl pr : Part} (hv : ZValid p0r pl pr) : pl.size + pr.size = 2 * p0r.size := by
  have := congrArg Part.size hv
  simp only [Part.size_catrev, Part.size_cat] at this
  omega

lemma zValid_initl (hl : p0l = rev p0r) : ZValid p0r (drop 1 p0l) (shiftPart p0l p0r) :=
  (catrev_drop_take p0l p0r).symm.trans (zValid_init hl)

lemma zValid_initr (hl : p0l = rev p0r) (hpos : 0 < p0r.size) :
    ZValid p0r (shiftPart p0r p0l) (drop 1 p0r) := by
  have h0 := zValid_init hl
  rcases p0r with _ | ⟨s, h, q⟩ | ⟨h, f1, q⟩ | ⟨h, f1, f2, q⟩ | ⟨h, f1, f2, f3, q⟩
  · simp [Part.size] at hpos
  all_goals simp only [shiftPart, Part.take, Part.cat, Part.drop]; exact h0

lemma valid_zshiftl (hl : p0l = rev p0r) (zi : ZpartLoc) {zp : Zpart} (hv : zp.Valid p0r) :
    (zshiftl p0l p0r zi zp).Valid p0r := by
  obtain ⟨_, pl, pr⟩ := zp
  rcases pl with _ | ⟨s, h, pl⟩ | ⟨h, f1, pl⟩ | ⟨h, f1, f2, pl⟩ | ⟨h, f1, f2, f3, pl⟩
  · exact zValid_initl hl
  all_goals cases pl <;> first | exact zValid_init hl | exact hv

lemma valid_zshiftr (hl : p0l = rev p0r) (hpos : 0 < p0r.size) (zi : ZpartLoc) {zp : Zpart}
    (hv : zp.Valid p0r) : (zshiftr p0l p0r zi zp).Valid p0r := by
  obtain ⟨_, pl, pr⟩ := zp
  rcases pr with _ | ⟨s, h, pr⟩ | ⟨h, f1, pr⟩ | ⟨h, f1, f2, pr⟩ | ⟨h, f1, f2, f3, pr⟩
  · exact zValid_initr hl hpos
  all_goals cases pr <;> first | exact zValid_init hl | exact hv

lemma zshiftl_eq_mk (zi : ZpartLoc) (zp : Zpart) :
    ∃ pl pr, zshiftl p0l p0r zi zp = .mk zi pl pr := by
  obtain ⟨_, pl, pr⟩ := zp
  rcases pl with _ | ⟨s, h, pl⟩ | ⟨h, f1, pl⟩ | ⟨h, f1, f2, pl⟩ | ⟨h, f1, f2, f3, pl⟩
  · exact ⟨_, _, rfl⟩
  all_goals cases pl <;> exact ⟨_, _, rfl⟩

lemma zshiftr_eq_mk (zi : ZpartLoc) (zp : Zpart) :
    ∃ pl pr, zshiftr p0l p0r zi zp = .mk zi pl pr := by
  obtain ⟨_, pl, pr⟩ := zp
  rcases pr with _ | ⟨s, h, pr⟩ | ⟨h, f1, pr⟩ | ⟨h, f1, f2, pr⟩ | ⟨h, f1, f2, f3, pr⟩
  · exact ⟨_, _, rfl⟩
  all_goals cases pr <;> exact ⟨_, _, rfl⟩

lemma proper_zshiftl (zi : ZpartLoc) (zp : Zpart) :
    (zshiftl p0l p0r zi zp).proper = (Zpart.mk zi .nil .nil).proper := by
  obtain ⟨pl, pr, e⟩ := zshiftl_eq_mk (p0l := p0l) (p0r := p0r) zi zp
  rw [e]; cases zi <;> rfl

lemma proper_zshiftr (zi : ZpartLoc) (zp : Zpart) :
    (zshiftr p0l p0r zi zp).proper = (Zpart.mk zi .nil .nil).proper := by
  obtain ⟨pl, pr, e⟩ := zshiftr_eq_mk (p0l := p0l) (p0r := p0r) zi zp
  rw [e]; cases zi <;> rfl

lemma zshiftr_eq (zi zi' : ZpartLoc) {pl pr : Part} (h : 1 < pr.size) :
    zshiftr p0l p0r zi' (.mk zi pl pr) = .mk zi' (shiftPart pr pl) (drop 1 pr) := by
  rcases pr with _ | ⟨s, h, pr⟩ | ⟨h, f1, pr⟩ | ⟨h, f1, f2, pr⟩ | ⟨h, f1, f2, f3, pr⟩
  · simp [Part.size] at h
  all_goals cases pr <;> first | rfl | simp [Part.size] at h

lemma face_iterate_size (hfit : G.ExactFitp x0 p0r) : G.face^[p0r.size] x0 = x0 := by
  rw [← hfit.1, face_iterate_arity]

/-- Gonthier's `zdart_shiftl`. -/
lemma zdart_zshiftl (hl : p0l = rev p0r) (hfit : G.ExactFitp x0 p0r) (zi zi' : ZpartLoc)
    (pl pr : Part) :
    G.zdart x0 (zshiftl p0l p0r zi (.mk zi' pl pr)) =
      G.zmove zi (G.edge (G.node (G.zorg x0 pl))) := by
  have hsl : p0l.size = G.arity x0 := by rw [hl, Part.size_rev, hfit.1]
  have hx : G.face^[p0l.size] x0 = x0 := by rw [hsl, face_iterate_arity]
  rcases pl with _ | ⟨s, h, pl⟩ | ⟨h, f1, pl⟩ | ⟨h, f1, f2, pl⟩ | ⟨h, f1, f2, f3, pl⟩
  · simp only [zshiftl, zdart, zorg, Part.size_drop, Part.size, Function.iterate_zero_apply]
    rw [hsl, edge_node_eq_of_arity (a := G.arity x0 - 1)]
    have := arity_pos x0; omega
  all_goals cases pl <;>
    simp only [zshiftl, zdart, zorg, Part.size, Function.iterate_succ_apply', edge_node_face,
      hx, Function.iterate_zero_apply]

/-- Gonthier's `zdart_shiftr`. -/
lemma zdart_zshiftr (hl : p0l = rev p0r) (hfit : G.ExactFitp x0 p0r) (zi zi' : ZpartLoc)
    {pl pr : Part} (hv : ZValid p0r pl pr) :
    G.zdart x0 (zshiftr p0l p0r zi (.mk zi' pl pr)) = G.zmove zi (G.face (G.zorg x0 pl)) := by
  have hsz := zValid_size hv
  have hsl : p0l.size = p0r.size := by rw [hl, Part.size_rev]
  have hx := face_iterate_size hfit
  have hpos : 0 < p0r.size := by rw [← hfit.1]; exact arity_pos x0
  rcases pr with _ | ⟨s, h, pr⟩ | ⟨h, f1, pr⟩ | ⟨h, f1, f2, pr⟩ | ⟨h, f1, f2, f3, pr⟩
  · simp only [zshiftr, zdart, zorg]
    congr 1
    have h1 : (shiftPart p0r p0l).size = 1 + p0r.size := by
      rcases p0r with _ | ⟨s, h, q⟩ | ⟨h, f1, q⟩ | ⟨h, f1, f2, q⟩ | ⟨h, f1, f2, f3, q⟩
      · simp [Part.size] at hpos
      all_goals simp only [shiftPart, Part.take, Part.cat, Part.size, hsl]; omega
    simp only [Part.size] at hsz
    rw [h1, Function.iterate_add_apply, hx, show pl.size = p0r.size + p0r.size by omega,
      Function.iterate_add_apply, hx, hx, Function.iterate_one]
  all_goals cases pr <;> simp only [zshiftr, zdart, zorg, Part.size, Function.iterate_succ_apply']
  all_goals
    congr 1
    simp only [Part.size] at hsz
    rw [← Function.iterate_succ_apply' G.face, show pl.size.succ = p0r.size + p0r.size by omega,
      Function.iterate_add_apply, hx, hx, hsl, hx]

/-- Gonthier's `zdart_stepL`. -/
lemma zdart_zstepL (hG : G.PlainCubicPentagonal) (hl : p0l = rev p0r) (hfit : G.ExactFitp x0 p0r)
    {zp : Zpart} (hv : zp.Valid p0r) :
    G.ZPfit x0 (G.qstepL (G.zdart x0 zp)) (zstepL p0l p0r zp) := by
  obtain ⟨zi, pl, pr⟩ := zp
  intro hp
  have hr := fitp_zorg hfit hv
  have hl' := fitp_zorg_drop hfit hv
  cases zi
  case zhub => simp only [zstepL]; rw [zdart_zshiftl hl hfit]; rfl
  case zhubr =>
    simp only [zstepL]; rw [zdart_zshiftr hl hfit _ _ hv]
    simp only [zdart, zmove]; clear hr hl' hp hv; zgeo
  case zhat =>
    simp only [zstepL] at hp ⊢
    rw [proper_zshiftr] at hp
    rw [zdart_zshiftr hl hfit _ _ hv]
    simp only [zdart, zmove]
    rcases pr with _ | ⟨s, h, pr⟩ | ⟨h, f1, pr⟩ | ⟨h, f1, f2, pr⟩ | ⟨h, f1, f2, f3, pr⟩
    · simp [zfanL, Zpart.proper] at hp
    · cases s <;> simp only [zfanL, Zpart.proper, Bool.false_eq_true] at hp
      simp only [fitp, locDart] at hr
      simp only [zfanL]
      rw [hG.plain.node_face,
        iterate_edge_node_of_arity (a := 3) (by rw [mem_pr55_eq hr.1])]
      clear hr hl' hp hv; zgeo
    all_goals
      simp only [fitp, locDart] at hr
      first
      | have ha : G.arity (G.edge (G.zorg x0 pl)) = _ := mem_pr66_eq hr.1
      | have ha : G.arity (G.edge (G.zorg x0 pl)) = _ := mem_pr77_eq hr.1
      | have ha : G.arity (G.edge (G.zorg x0 pl)) = _ := mem_pr88_eq hr.1
      simp only [zfanL]
      rw [hG.plain.node_face, iterate_edge_node_of_arity (a := 3) (by rw [ha])]
      clear hr hl' hp hv; zgeo
  case zhatl =>
    simp only [zstepL] at hp ⊢
    rcases pl with _ | ⟨s, h, pl⟩ | ⟨h, f1, pl⟩ | ⟨h, f1, f2, pl⟩ | ⟨h, f1, f2, f3, pl⟩
    · simp [zfanR, Zpart.proper] at hp
    · cases s <;> simp only [zfanR, Zpart.proper, Bool.false_eq_true] at hp
      simp only [fitp, locDart, Part.drop, Part.take, Part.cat, zorg] at hl'
      have ha := mem_pr55_eq hl'.1
      simp only [zdart, zmove, zfanR, zorg, Part.size, Function.iterate_succ_apply' _ pl.size,
        hG.plain.node_face]
      rw [← iterate_edge_node_of_arity (z := G.edge (G.face^[pl.size] x0)) (a := 2) (k := 3)
        (by rw [ha])]
      clear hr hl' hp hv ha; zgeo
    all_goals
      simp only [fitp, locDart, Part.drop, Part.take, Part.cat, zorg] at hl'
      first
      | have ha := mem_pr66_eq hl'.1
      | have ha := mem_pr77_eq hl'.1
      | have ha := mem_pr88_eq hl'.1
      simp only [zdart, zmove, zfanR, zorg, Part.size, Function.iterate_succ_apply' _ pl.size,
        hG.plain.node_face]
      first
      | rw [← iterate_edge_node_of_arity (z := G.edge (G.face^[pl.size] x0)) (a := 3) (k := 3)
          (by rw [ha])]
      | rw [← iterate_edge_node_of_arity (z := G.edge (G.face^[pl.size] x0)) (a := 4) (k := 3)
          (by rw [ha])]
      | rw [← iterate_edge_node_of_arity (z := G.edge (G.face^[pl.size] x0)) (a := 5) (k := 3)
          (by rw [ha])]
      clear hr hl' hp hv ha; zgeo
  all_goals first
    | (simp [zstepL, Zpart.proper] at hp; done)
    | (simp only [zstepL, zdart, zmove]; clear hr hl' hp hv; zgeo)

/-- Gonthier's `zdart_stepR`. -/
lemma zdart_zstepR (hG : G.PlainCubicPentagonal) (hl : p0l = rev p0r) (hfit : G.ExactFitp x0 p0r)
    {zp : Zpart} (hv : zp.Valid p0r) :
    G.ZPfit x0 (G.qstepR (G.zdart x0 zp)) (zstepR p0l p0r zp) := by
  obtain ⟨zi, pl, pr⟩ := zp
  intro hp
  have hr := fitp_zorg hfit hv
  have hl' := fitp_zorg_drop hfit hv
  cases zi
  case zhub =>
    simp only [zstepR]; rw [zdart_zshiftr hl hfit _ _ hv]
    simp only [zdart, zmove]; clear hr hl' hp hv; zgeo
  case zhubl =>
    simp only [zstepR]; rw [zdart_zshiftl hl hfit]
    simp only [zdart, zmove]; clear hr hl' hp hv; zgeo
  case zfan0r =>
    simp only [zstepR]; rw [zdart_zshiftl hl hfit]
    simp only [zdart, zmove]; clear hr hl' hp hv; zgeo
  case zhatr =>
    simp only [zstepR] at hp ⊢
    rw [proper_zshiftr] at hp
    rw [zdart_zshiftr hl hfit _ _ hv]
    simp only [zdart, zmove]
    rcases pr with _ | ⟨s, h, pr⟩ | ⟨h, f1, pr⟩ | ⟨h, f1, f2, pr⟩ | ⟨h, f1, f2, f3, pr⟩
    · simp [zfanL, Zpart.proper] at hp
    · cases s <;> simp only [zfanL, Zpart.proper, Bool.false_eq_true] at hp
      simp only [fitp, locDart] at hr
      simp only [zfanL]
      rw [hG.plain.node_face,
        iterate_edge_node_of_arity (a := 3) (by rw [mem_pr55_eq hr.1])]
      clear hr hl' hp hv; zgeo
    all_goals
      simp only [fitp, locDart] at hr
      first
      | have ha : G.arity (G.edge (G.zorg x0 pl)) = _ := mem_pr66_eq hr.1
      | have ha : G.arity (G.edge (G.zorg x0 pl)) = _ := mem_pr77_eq hr.1
      | have ha : G.arity (G.edge (G.zorg x0 pl)) = _ := mem_pr88_eq hr.1
      simp only [zfanL]
      rw [hG.plain.node_face, iterate_edge_node_of_arity (a := 3) (by rw [ha])]
      clear hr hl' hp hv; zgeo
  case zhat =>
    simp only [zstepR] at hp ⊢
    rcases pl with _ | ⟨s, h, pl⟩ | ⟨h, f1, pl⟩ | ⟨h, f1, f2, pl⟩ | ⟨h, f1, f2, f3, pl⟩
    · simp [zfanR, Zpart.proper] at hp
    · cases s <;> simp only [zfanR, Zpart.proper, Bool.false_eq_true] at hp
      simp only [fitp, locDart, Part.drop, Part.take, Part.cat, zorg] at hl'
      have ha := mem_pr55_eq hl'.1
      simp only [zdart, zmove, zfanR, zorg, Part.size, Function.iterate_succ_apply' _ pl.size,
        hG.plain.node_face]
      rw [← iterate_edge_node_of_arity (z := G.edge (G.face^[pl.size] x0)) (a := 2) (k := 3)
        (by rw [ha])]
      clear hr hl' hp hv ha; zgeo
    all_goals
      simp only [fitp, locDart, Part.drop, Part.take, Part.cat, zorg] at hl'
      first
      | have ha := mem_pr66_eq hl'.1
      | have ha := mem_pr77_eq hl'.1
      | have ha := mem_pr88_eq hl'.1
      simp only [zdart, zmove, zfanR, zorg, Part.size, Function.iterate_succ_apply' _ pl.size,
        hG.plain.node_face]
      first
      | rw [← iterate_edge_node_of_arity (z := G.edge (G.face^[pl.size] x0)) (a := 3) (k := 3)
          (by rw [ha])]
      | rw [← iterate_edge_node_of_arity (z := G.edge (G.face^[pl.size] x0)) (a := 4) (k := 3)
          (by rw [ha])]
      | rw [← iterate_edge_node_of_arity (z := G.edge (G.face^[pl.size] x0)) (a := 5) (k := 3)
          (by rw [ha])]
      clear hr hl' hp hv ha; zgeo
  all_goals first
    | (simp [zstepR, Zpart.proper] at hp; done)
    | (simp only [zstepR, zdart, zmove]; clear hr hl' hp hv; zgeo)

/-- Gonthier's `zdart_stepLt`: `zstepLt` follows `qstepL` when the arity of the zipper dart is
the top of its range. -/
lemma zdart_zstepLt (hG : G.PlainCubicPentagonal) (hl : p0l = rev p0r) (hfit : G.ExactFitp x0 p0r)
    {ahub : Qarity} {zp : Zpart}
    (htop : G.arity (G.zdart x0 zp) = (topqa (zrange ahub zp)).toNat) (hv : zp.Valid p0r) :
    G.ZPfit x0 (G.qstepL (G.zdart x0 zp)) (zstepLt p0l p0r zp) := by
  obtain ⟨zi, pl, pr⟩ := zp
  by_cases hz : zstepLt p0l p0r (.mk zi pl pr) = zstepL p0l p0r (.mk zi pl pr)
  · rw [hz]; exact zdart_zstepL hG hl hfit hv
  cases zi <;> try (exfalso; exact hz rfl)
  rcases pl with _ | ⟨s, h, pl⟩ | ⟨h, f1, pl⟩ | ⟨h, f1, f2, pl⟩ | ⟨h, f1, f2, f3, pl⟩ <;>
    try (exfalso; exact hz rfl)
  cases s <;> try (exfalso; exact hz rfl)
  all_goals
    intro _
    have ha : G.arity (G.edge (G.face^[pl.size] x0)) = 6 := by
      rw [← arity_face] at htop
      simp only [zdart, zmove, zorg, zrange, getSpoke, topqa, Qarity.toNat, Part.size] at htop
      clear hz hv; zgeo; exact htop
    simp only [zstepLt, zfanRt, zdart, zmove, zorg, Part.size,
      Function.iterate_succ_apply' _ pl.size, hG.plain.node_face]
    rw [← iterate_edge_node_of_arity (z := G.edge (G.face^[pl.size] x0)) (a := 3) (k := 3)
      (by rw [ha])]
    clear hz hv ha htop; zgeo

/-- Gonthier's `zdart_stepRt`: `zstepRt` follows `qstepR` when the arity of the zipper dart is
the top of its range. -/
lemma zdart_zstepRt (hG : G.PlainCubicPentagonal) (hl : p0l = rev p0r) (hfit : G.ExactFitp x0 p0r)
    {ahub : Qarity} {zp : Zpart}
    (htop : G.arity (G.zdart x0 zp) = (topqa (zrange ahub zp)).toNat) (hv : zp.Valid p0r) :
    G.ZPfit x0 (G.qstepR (G.zdart x0 zp)) (zstepRt p0l p0r zp) := by
  obtain ⟨zi, pl, pr⟩ := zp
  by_cases hz : zstepRt p0l p0r (.mk zi pl pr) = zstepR p0l p0r (.mk zi pl pr)
  · rw [hz]; exact zdart_zstepR hG hl hfit hv
  cases zi <;> try (exfalso; exact hz rfl)
  rcases pr with _ | ⟨s, h, pr⟩ | ⟨h, f1, pr⟩ | ⟨h, f1, f2, pr⟩ | ⟨h, f1, f2, f3, pr⟩ <;>
    try (exfalso; exact hz rfl)
  cases s <;> try (exfalso; exact hz rfl)
  all_goals
    intro _
    have ha : G.arity (G.edge (G.zorg x0 pl)) = 6 := by
      simp only [zdart, zmove, zrange, getSpoke, topqa, Qarity.toNat] at htop
      clear hz hv; zgeo; exact htop
    simp only [zstepRt, zfanLt]
    rw [zdart_zshiftr hl hfit _ _ hv]
    simp only [zmove]
    rw [hG.plain.node_face, iterate_edge_node_of_arity (a := 3) (by rw [ha])]
    clear hz hv ha htop; simp only [zdart, zmove]; zgeo

variable (G) in
/-- **Part updates** (Gonthier's `part_update`): the constructor `pc` only affects the range at
location `i`: `(pc r p).size = p.size + 1`, and if `x` fits `pc r p` then the arity at
`locDart i x` lies in `r`, and `x` fits `pc r' p` for every range `r'` containing it. -/
def PartUpdate (pc : Prange → Part → Part) (i : SubpartLoc) : Prop :=
  ∀ r p, (pc r p).size = p.size + 1 ∧ ∀ x, G.fitp x (pc r p) →
    r.mem (G.arity (G.locDart i x)) = true ∧
      ∀ r', r'.mem (G.arity (G.locDart i x)) = true → G.fitp x (pc r' p)

lemma updatePs (h : Prange) : G.PartUpdate (fun r => cons r h) .spoke :=
  fun _ _ => ⟨rfl, fun _ hx => ⟨hx.1, fun _ hr' => ⟨hr', hx.2⟩⟩⟩

lemma updatePh (s : Prange) : G.PartUpdate (fun r => cons s r) .hat :=
  fun _ _ => ⟨rfl, fun _ hx => ⟨hx.2.1, fun _ hr' => ⟨hx.1, hr', hx.2.2⟩⟩⟩

lemma updateP6h (f1 : Prange) : G.PartUpdate (fun r => cons6 r f1) .hat :=
  fun _ _ => ⟨rfl, fun _ hx => ⟨hx.2.1, fun _ hr' => ⟨hx.1, hr', hx.2.2⟩⟩⟩

lemma updateP6f1 (h : Prange) : G.PartUpdate (fun r => cons6 h r) .fan1 :=
  fun _ _ => ⟨rfl, fun _ hx => ⟨hx.2.2.1, fun _ hr' => ⟨hx.1, hx.2.1, hr', hx.2.2.2⟩⟩⟩

lemma updateP7h (f1 f2 : Prange) : G.PartUpdate (fun r => cons7 r f1 f2) .hat :=
  fun _ _ => ⟨rfl, fun _ hx => ⟨hx.2.1, fun _ hr' => ⟨hx.1, hr', hx.2.2⟩⟩⟩

lemma updateP7f1 (h f2 : Prange) : G.PartUpdate (fun r => cons7 h r f2) .fan1 :=
  fun _ _ => ⟨rfl, fun _ hx => ⟨hx.2.2.1, fun _ hr' => ⟨hx.1, hx.2.1, hr', hx.2.2.2⟩⟩⟩

lemma updateP7f2 (h f1 : Prange) : G.PartUpdate (fun r => cons7 h f1 r) .fan2 :=
  fun _ _ => ⟨rfl, fun _ hx => ⟨hx.2.2.2.1,
    fun _ hr' => ⟨hx.1, hx.2.1, hx.2.2.1, hr', hx.2.2.2.2⟩⟩⟩

lemma updateP8h (f1 f2 f3 : Prange) : G.PartUpdate (fun r => cons8 r f1 f2 f3) .hat :=
  fun _ _ => ⟨rfl, fun _ hx => ⟨hx.2.1, fun _ hr' => ⟨hx.1, hr', hx.2.2⟩⟩⟩

lemma updateP8f1 (h f2 f3 : Prange) : G.PartUpdate (fun r => cons8 h r f2 f3) .fan1 :=
  fun _ _ => ⟨rfl, fun _ hx => ⟨hx.2.2.1, fun _ hr' => ⟨hx.1, hx.2.1, hr', hx.2.2.2⟩⟩⟩

lemma updateP8f2 (h f1 f3 : Prange) : G.PartUpdate (fun r => cons8 h f1 r f3) .fan2 :=
  fun _ _ => ⟨rfl, fun _ hx => ⟨hx.2.2.2.1,
    fun _ hr' => ⟨hx.1, hx.2.1, hx.2.2.1, hr', hx.2.2.2.2⟩⟩⟩

lemma updateP8f3 (h f1 f2 : Prange) : G.PartUpdate (fun r => cons8 h f1 f2 r) .fan3 :=
  fun _ _ => ⟨rfl, fun _ hx => ⟨hx.2.2.2.2.1,
    fun _ hr' => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hr', hx.2.2.2.2.2⟩⟩⟩

lemma size_take_of_le {n : ℕ} {p : Part} (h : n ≤ p.size) : (take n p).size = n := by
  have := congrArg Part.size (Part.cat_take_drop n p)
  simp only [Part.size_cat, Part.size_drop] at this
  omega

lemma fitp_take (n : ℕ) {p : Part} {x : G.Dart} (h : G.fitp x p) : G.fitp x (take n p) := by
  rw [← Part.cat_take_drop n p, fitp_cat] at h
  exact h.1

lemma fitqa_cases {r : Prange} {qa : Qarity} (h : fitqa r qa = true) :
    (r = pr55 ∧ qa = .qa5) ∨ (r = pr56 ∧ qa = .qa6) ∨ (r = pr66 ∧ qa = .qa6) ∨
    (r = pr57 ∧ qa = .qa7) ∨ (r = pr67 ∧ qa = .qa7) ∨ (r = pr77 ∧ qa = .qa7) ∨
    (r = pr58 ∧ qa = .qa8) ∨ (r = pr68 ∧ qa = .qa8) ∨ (r = pr78 ∧ qa = .qa8) ∨
    (r = pr88 ∧ qa = .qa8) := by
  cases r <;> cases qa <;> simp_all [fitqa]

lemma fitqa_topqa {r : Prange} {qa : Qarity} (h : fitqa r qa = true) : topqa r = qa := by
  rcases fitqa_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- Gonthier's `red_pcons_fit`: if the range `r` at location `i` of the subpart at the zipper
origin has top value `qa`, and `redPcons` succeeds, then the arity there is `qa`. -/
lemma redPcons_fit {ahub : Qarity} {redRec : Part → Bool}
    (hrec : ∀ (x : G.Dart) p, G.arity x = ahub.toNat → G.ExactFitp x p → redRec p = false)
    (hx0 : G.arity x0 = ahub.toNat) (hfit : G.ExactFitp x0 p0r)
    {pc : Prange → Part → Part} {i : SubpartLoc} (hpc : G.PartUpdate pc i)
    {r : Prange} {pl pr : Part} (hv : ZValid p0r pl (pc r pr)) {qa : Qarity}
    (hqa : fitqa r qa = true) (hred : redPcons ahub redRec p0r pc r pr = true) :
    G.arity (G.locDart i (G.zorg x0 pl)) = qa.toNat := by
  set y := G.zorg x0 pl
  have hy : G.arity y = ahub.toNat := by
    show G.arity (G.face^[pl.size] x0) = _; rw [arity_face_iterate, hx0]
  have hsz := zValid_size hv
  obtain ⟨hpsz, hpfit⟩ := hpc r pr
  obtain ⟨hmem, hrep⟩ := hpfit y (fitp_zorg hfit hv)
  have hpop : ∀ r', r'.mem (G.arity (G.locDart i y)) = true →
      redRec (take ahub.toNat (cat (pc r' pr) p0r)) = false := by
    intro r' hr'
    apply hrec y _ hy
    have hfit' : G.fitp y (cat (pc r' pr) p0r) := by
      rw [fitp_cat]
      refine ⟨hrep r' hr', ?_⟩
      have h2 : (pc r' pr).size = pr.size + 1 := (hpc r' pr).1
      show G.fitp (G.face^[(pc r' pr).size] (G.face^[pl.size] x0)) p0r
      rw [h2, ← Function.iterate_add_apply,
        show pr.size + 1 + pl.size = p0r.size + p0r.size by omega,
        Function.iterate_add_apply, face_iterate_size hfit, face_iterate_size hfit]
      exact hfit.2
    refine ⟨?_, fitp_take _ hfit'⟩
    rw [size_take_of_le, hy]
    rw [Part.size_cat, ← hfit.1, hx0]; omega
  have hm := hmem
  rw [Prange.mem_iff] at hm
  rcases fitqa_cases hqa with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [Prange.lo, Prange.hi, Qarity.toNat] at hm ⊢ <;>
    simp only [redPcons] at hred <;>
    first
    | omega
    | (by_contra hne
       rw [hpop _ (by rw [Prange.mem_iff]; simp only [Prange.lo, Prange.hi]; omega)] at hred
       simp at hred)

/-- **Sound recursive checks**: `redRec p` fails for every part `p` that fits exactly at a dart
of arity `ahub`: `∀ x p, arity x = ahub → ExactFitp x p → redRec p = false`. -/
def RecSound (G : Hypermap) (ahub : Qarity) (redRec : Part → Bool) : Prop :=
  ∀ (x : G.Dart) p, G.arity x = ahub.toNat → G.ExactFitp x p → redRec p = false

/-- Gonthier's `red_popr_spoke_fit`. -/
lemma redPoprSpoke_fit {ahub : Qarity} {redRec : Part → Bool}
    (hrec : RecSound G ahub redRec) (hx0 : G.arity x0 = ahub.toNat) (hfit : G.ExactFitp x0 p0r)
    {pl pr : Part} (hv : ZValid p0r pl pr) {qa : Qarity} (hqa : fitqa (getSpoke pr) qa = true)
    (hred : redPoprSpoke ahub redRec p0r pr = true) :
    G.arity (G.edge (G.zorg x0 pl)) = qa.toNat := by
  have hr := fitp_zorg hfit hv
  rcases pr with _ | ⟨s, h, pr⟩ | ⟨h, f1, pr⟩ | ⟨h, f1, f2, pr⟩ | ⟨h, f1, f2, f3, pr⟩
  · simp [getSpoke, fitqa] at hqa
  · exact redPcons_fit hrec hx0 hfit (updatePs h) hv hqa hred
  all_goals
    rw [← fitqa_topqa hqa]
    first
    | exact mem_pr66_eq hr.1
    | exact mem_pr77_eq hr.1
    | exact mem_pr88_eq hr.1

/-- Gonthier's `red_popr_hat_fit`. -/
lemma redPoprHat_fit {ahub : Qarity} {redRec : Part → Bool}
    (hrec : RecSound G ahub redRec) (hx0 : G.arity x0 = ahub.toNat) (hfit : G.ExactFitp x0 p0r)
    {pl pr : Part} (hv : ZValid p0r pl pr) {qa : Qarity} (hqa : fitqa (getHat pr) qa = true)
    (hred : redPoprHat ahub redRec p0r pr = true) :
    G.arity (G.locDart .hat (G.zorg x0 pl)) = qa.toNat := by
  rcases pr with _ | ⟨s, h, pr⟩ | ⟨h, f1, pr⟩ | ⟨h, f1, f2, pr⟩ | ⟨h, f1, f2, f3, pr⟩
  · simp [getHat, nextHat, fitqa] at hqa
  · exact redPcons_fit hrec hx0 hfit (updatePh s) hv hqa hred
  · exact redPcons_fit hrec hx0 hfit (updateP6h f1) hv hqa hred
  · exact redPcons_fit hrec hx0 hfit (updateP7h f1 f2) hv hqa hred
  · exact redPcons_fit hrec hx0 hfit (updateP8h f1 f2 f3) hv hqa hred

/-- Gonthier's `red_popl_spoke_fit`. -/
lemma redPoplSpoke_fit (hG : G.PlainCubicPentagonal) {ahub : Qarity} {redRec : Part → Bool}
    (hrec : RecSound G ahub redRec) (hx0 : G.arity x0 = ahub.toNat) (hfit : G.ExactFitp x0 p0r)
    {pl pr : Part} (hv : ZValid p0r pl pr) {qa : Qarity} (hqa : fitqa (getSpoke pl) qa = true)
    (hred : redPoplSpoke ahub redRec p0r pl pr = true) :
    G.arity (G.node (G.zorg x0 pl)) = qa.toNat := by
  rcases pl with _ | ⟨s, h, pl⟩ | ⟨h, f1, pl⟩ | ⟨h, f1, f2, pl⟩ | ⟨h, f1, f2, f3, pl⟩
  · simp [getSpoke, fitqa] at hqa
  all_goals
    simp only [zorg, Part.size, Function.iterate_succ_apply' _ pl.size, hG.plain.node_face]
  · exact redPcons_fit hrec hx0 hfit (updatePs h) (pl := pl) hv hqa hred
  all_goals
    have hr := (fitp_zorg hfit (pl := pl) hv).1
    rw [← fitqa_topqa hqa]
    first
    | exact mem_pr66_eq hr
    | exact mem_pr77_eq hr
    | exact mem_pr88_eq hr

/-- Gonthier's `red_popl_hat_fit`. -/
lemma redPoplHat_fit (hG : G.PlainCubicPentagonal) {ahub : Qarity} {redRec : Part → Bool}
    (hrec : RecSound G ahub redRec) (hx0 : G.arity x0 = ahub.toNat) (hfit : G.ExactFitp x0 p0r)
    {pl pr : Part} (hv : ZValid p0r pl pr) {qa : Qarity} (hqa : fitqa (getHat pl) qa = true)
    (hred : redPoplHat ahub redRec p0r pl pr = true) :
    G.arity (G.edge (G.face^[2] (G.node (G.zorg x0 pl)))) = qa.toNat := by
  rcases pl with _ | ⟨s, h, pl⟩ | ⟨h, f1, pl⟩ | ⟨h, f1, f2, pl⟩ | ⟨h, f1, f2, f3, pl⟩
  · simp [getHat, nextHat, fitqa] at hqa
  all_goals
    simp only [zorg, Part.size, Function.iterate_succ_apply' _ pl.size, hG.plain.node_face]
  · exact redPcons_fit hrec hx0 hfit (updatePh s) (pl := pl) hv hqa hred
  · exact redPcons_fit hrec hx0 hfit (updateP6h f1) (pl := pl) hv hqa hred
  · exact redPcons_fit hrec hx0 hfit (updateP7h f1 f2) (pl := pl) hv hqa hred
  · exact redPcons_fit hrec hx0 hfit (updateP8h f1 f2 f3) (pl := pl) hv hqa hred

/-- Gonthier's `red_popl_fan1l_fit`. -/
lemma redPoplFan1l_fit (hG : G.PlainCubicPentagonal) {ahub : Qarity} {redRec : Part → Bool}
    (hrec : RecSound G ahub redRec) (hx0 : G.arity x0 = ahub.toNat) (hfit : G.ExactFitp x0 p0r)
    {pl pr : Part} (hv : ZValid p0r pl pr) {qa : Qarity} (hqa : fitqa (getFan1l pl) qa = true)
    (hred : redPoplFan1l ahub redRec p0r pl pr = true) :
    G.arity (G.zdart x0 (.mk zfan1l pl pr)) = qa.toNat := by
  rcases pl with _ | ⟨s, h, pl⟩ | ⟨h, f1, pl⟩ | ⟨h, f1, f2, pl⟩ | ⟨h, f1, f2, f3, pl⟩
  · simp [getFan1l, fitqa] at hqa
  · simp [getFan1l, fitqa] at hqa
  · have hz : G.zorg x0 (cons6 h f1 pl) = G.face (G.zorg x0 pl) :=
      Function.iterate_succ_apply' _ _ _
    have hs := (fitp_zorg hfit (pl := pl) (pr := cons6 h f1 pr) hv).1
    rw [← redPcons_fit hrec hx0 hfit (updateP6f1 h) (pl := pl) hv hqa hred]
    simp only [zdart, zmove, hz, hG.plain.node_face, locDart]
    rw [iterate_edge_node_of_arity (a := 3) (by exact mem_pr66_eq hs), arity_face]
  · have hz : G.zorg x0 (cons7 h f1 f2 pl) = G.face (G.zorg x0 pl) :=
      Function.iterate_succ_apply' _ _ _
    have hs := (fitp_zorg hfit (pl := pl) (pr := cons7 h f1 f2 pr) hv).1
    rw [← redPcons_fit hrec hx0 hfit (updateP7f2 h f1) (pl := pl) hv hqa hred]
    simp only [zdart, zmove, hz, hG.plain.node_face, locDart]
    rw [iterate_edge_node_of_arity (a := 4) (by exact mem_pr77_eq hs), arity_face]
  · have hz : G.zorg x0 (cons8 h f1 f2 f3 pl) = G.face (G.zorg x0 pl) :=
      Function.iterate_succ_apply' _ _ _
    have hs := (fitp_zorg hfit (pl := pl) (pr := cons8 h f1 f2 f3 pr) hv).1
    rw [← redPcons_fit hrec hx0 hfit (updateP8f3 h f1 f2) (pl := pl) hv hqa hred]
    simp only [zdart, zmove, hz, hG.plain.node_face, locDart]
    rw [iterate_edge_node_of_arity (a := 5) (by exact mem_pr88_eq hs), arity_face]

/-- Gonthier's `red_popl_fan2l_fit`. -/
lemma redPoplFan2l_fit (hG : G.PlainCubicPentagonal) {ahub : Qarity} {redRec : Part → Bool}
    (hrec : RecSound G ahub redRec) (hx0 : G.arity x0 = ahub.toNat) (hfit : G.ExactFitp x0 p0r)
    {pl pr : Part} (hv : ZValid p0r pl pr) {qa : Qarity} (hqa : fitqa (getFan2l pl) qa = true)
    (hred : redPoplFan2l ahub redRec p0r pl pr = true) :
    G.arity (G.zdart x0 (.mk zfan2l pl pr)) = qa.toNat := by
  rcases pl with _ | ⟨s, h, pl⟩ | ⟨h, f1, pl⟩ | ⟨h, f1, f2, pl⟩ | ⟨h, f1, f2, f3, pl⟩
  · simp [getFan2l, fitqa] at hqa
  · simp [getFan2l, fitqa] at hqa
  · simp [getFan2l, fitqa] at hqa
  · have hz : G.zorg x0 (cons7 h f1 f2 pl) = G.face (G.zorg x0 pl) :=
      Function.iterate_succ_apply' _ _ _
    have hs := (fitp_zorg hfit (pl := pl) (pr := cons7 h f1 f2 pr) hv).1
    rw [← redPcons_fit hrec hx0 hfit (updateP7f1 h f2) (pl := pl) hv hqa hred]
    simp only [zdart, zmove, hz, hG.plain.node_face, locDart]
    rw [iterate_edge_node_of_arity (a := 3) (by exact mem_pr77_eq hs), arity_face]
  · have hz : G.zorg x0 (cons8 h f1 f2 f3 pl) = G.face (G.zorg x0 pl) :=
      Function.iterate_succ_apply' _ _ _
    have hs := (fitp_zorg hfit (pl := pl) (pr := cons8 h f1 f2 f3 pr) hv).1
    rw [← redPcons_fit hrec hx0 hfit (updateP8f2 h f1 f3) (pl := pl) hv hqa hred]
    simp only [zdart, zmove, hz, hG.plain.node_face, locDart]
    rw [iterate_edge_node_of_arity (a := 4) (by exact mem_pr88_eq hs), arity_face]

/-- Gonthier's `red_popl_fan3l_fit`. -/
lemma redPoplFan3l_fit (hG : G.PlainCubicPentagonal) {ahub : Qarity} {redRec : Part → Bool}
    (hrec : RecSound G ahub redRec) (hx0 : G.arity x0 = ahub.toNat) (hfit : G.ExactFitp x0 p0r)
    {pl pr : Part} (hv : ZValid p0r pl pr) {qa : Qarity} (hqa : fitqa (getFan3l pl) qa = true)
    (hred : redPoplFan3l ahub redRec p0r pl pr = true) :
    G.arity (G.zdart x0 (.mk zfan3l pl pr)) = qa.toNat := by
  rcases pl with _ | ⟨s, h, pl⟩ | ⟨h, f1, pl⟩ | ⟨h, f1, f2, pl⟩ | ⟨h, f1, f2, f3, pl⟩
  · simp [getFan3l, fitqa] at hqa
  · simp [getFan3l, fitqa] at hqa
  · simp [getFan3l, fitqa] at hqa
  · simp [getFan3l, fitqa] at hqa
  · have hz : G.zorg x0 (cons8 h f1 f2 f3 pl) = G.face (G.zorg x0 pl) :=
      Function.iterate_succ_apply' _ _ _
    have hs := (fitp_zorg hfit (pl := pl) (pr := cons8 h f1 f2 f3 pr) hv).1
    rw [← redPcons_fit hrec hx0 hfit (updateP8f1 h f2 f3) (pl := pl) hv hqa hred]
    simp only [zdart, zmove, hz, hG.plain.node_face, locDart]
    rw [iterate_edge_node_of_arity (a := 3) (by exact mem_pr88_eq hs), arity_face]

/-- Gonthier's `red_popl_fan1r_fit`. -/
lemma redPoplFan1r_fit (hG : G.PlainCubicPentagonal) {ahub : Qarity} {redRec : Part → Bool}
    (hrec : RecSound G ahub redRec) (hx0 : G.arity x0 = ahub.toNat) (hfit : G.ExactFitp x0 p0r)
    {pl pr : Part} (hv : ZValid p0r pl pr) {qa : Qarity} (hqa : fitqa (getFan1r pl) qa = true)
    (hred : redPoplFan1r ahub redRec p0r pl pr = true) :
    G.arity (G.zdart x0 (.mk zfan1r pl pr)) = qa.toNat := by
  rcases pl with _ | ⟨s, h, pl⟩ | ⟨h, f1, pl⟩ | ⟨h, f1, f2, pl⟩ | ⟨h, f1, f2, f3, pl⟩
  · simp [getFan1r, fitqa] at hqa
  · simp [getFan1r, fitqa] at hqa
  · have hz : G.zorg x0 (cons6 h f1 pl) = G.face (G.zorg x0 pl) :=
      Function.iterate_succ_apply' _ _ _
    have hs := (fitp_zorg hfit (pl := pl) (pr := cons6 h f1 pr) hv).1
    rw [← redPcons_fit hrec hx0 hfit (updateP6f1 h) (pl := pl) hv hqa hred]
    simp only [zdart, zmove, hz, hG.plain.node_face, locDart]
  · have hz : G.zorg x0 (cons7 h f1 f2 pl) = G.face (G.zorg x0 pl) :=
      Function.iterate_succ_apply' _ _ _
    have hs := (fitp_zorg hfit (pl := pl) (pr := cons7 h f1 f2 pr) hv).1
    rw [← redPcons_fit hrec hx0 hfit (updateP7f1 h f2) (pl := pl) hv hqa hred]
    simp only [zdart, zmove, hz, hG.plain.node_face, locDart]
  · have hz : G.zorg x0 (cons8 h f1 f2 f3 pl) = G.face (G.zorg x0 pl) :=
      Function.iterate_succ_apply' _ _ _
    have hs := (fitp_zorg hfit (pl := pl) (pr := cons8 h f1 f2 f3 pr) hv).1
    rw [← redPcons_fit hrec hx0 hfit (updateP8f1 h f2 f3) (pl := pl) hv hqa hred]
    simp only [zdart, zmove, hz, hG.plain.node_face, locDart]

/-- Gonthier's `red_popl_fan2r_fit`. -/
lemma redPoplFan2r_fit (hG : G.PlainCubicPentagonal) {ahub : Qarity} {redRec : Part → Bool}
    (hrec : RecSound G ahub redRec) (hx0 : G.arity x0 = ahub.toNat) (hfit : G.ExactFitp x0 p0r)
    {pl pr : Part} (hv : ZValid p0r pl pr) {qa : Qarity} (hqa : fitqa (getFan2r pl) qa = true)
    (hred : redPoplFan2r ahub redRec p0r pl pr = true) :
    G.arity (G.zdart x0 (.mk zfan2r pl pr)) = qa.toNat := by
  rcases pl with _ | ⟨s, h, pl⟩ | ⟨h, f1, pl⟩ | ⟨h, f1, f2, pl⟩ | ⟨h, f1, f2, f3, pl⟩
  · simp [getFan2r, fitqa] at hqa
  · simp [getFan2r, fitqa] at hqa
  · simp [getFan2r, fitqa] at hqa
  · have hz : G.zorg x0 (cons7 h f1 f2 pl) = G.face (G.zorg x0 pl) :=
      Function.iterate_succ_apply' _ _ _
    have hs := (fitp_zorg hfit (pl := pl) (pr := cons7 h f1 f2 pr) hv).1
    rw [← redPcons_fit hrec hx0 hfit (updateP7f2 h f1) (pl := pl) hv hqa hred]
    simp only [zdart, zmove, hz, hG.plain.node_face, locDart]
  · have hz : G.zorg x0 (cons8 h f1 f2 f3 pl) = G.face (G.zorg x0 pl) :=
      Function.iterate_succ_apply' _ _ _
    have hs := (fitp_zorg hfit (pl := pl) (pr := cons8 h f1 f2 f3 pr) hv).1
    rw [← redPcons_fit hrec hx0 hfit (updateP8f2 h f1 f3) (pl := pl) hv hqa hred]
    simp only [zdart, zmove, hz, hG.plain.node_face, locDart]

/-- Gonthier's `red_popl_fan3r_fit`. -/
lemma redPoplFan3r_fit (hG : G.PlainCubicPentagonal) {ahub : Qarity} {redRec : Part → Bool}
    (hrec : RecSound G ahub redRec) (hx0 : G.arity x0 = ahub.toNat) (hfit : G.ExactFitp x0 p0r)
    {pl pr : Part} (hv : ZValid p0r pl pr) {qa : Qarity} (hqa : fitqa (getFan3r pl) qa = true)
    (hred : redPoplFan3r ahub redRec p0r pl pr = true) :
    G.arity (G.zdart x0 (.mk zfan3r pl pr)) = qa.toNat := by
  rcases pl with _ | ⟨s, h, pl⟩ | ⟨h, f1, pl⟩ | ⟨h, f1, f2, pl⟩ | ⟨h, f1, f2, f3, pl⟩
  · simp [getFan3r, fitqa] at hqa
  · simp [getFan3r, fitqa] at hqa
  · simp [getFan3r, fitqa] at hqa
  · simp [getFan3r, fitqa] at hqa
  · have hz : G.zorg x0 (cons8 h f1 f2 f3 pl) = G.face (G.zorg x0 pl) :=
      Function.iterate_succ_apply' _ _ _
    have hs := (fitp_zorg hfit (pl := pl) (pr := cons8 h f1 f2 f3 pr) hv).1
    rw [← redPcons_fit hrec hx0 hfit (updateP8f3 h f1 f2) (pl := pl) hv hqa hred]
    simp only [zdart, zmove, hz, hG.plain.node_face, locDart]

/-- Gonthier's `red_pop_fit`: if `redPop` succeeds on a valid zipper part whose range has top
value `qa`, then the arity of its dart is `qa`. -/
lemma redPop_fit (hG : G.PlainCubicPentagonal) {ahub : Qarity} {redRec : Part → Bool}
    (hrec : RecSound G ahub redRec) (hx0 : G.arity x0 = ahub.toNat) (hfit : G.ExactFitp x0 p0r)
    {zp : Zpart} (hv : zp.Valid p0r) {qa : Qarity} (hqa : fitqa (zrange ahub zp) qa = true)
    (hred : redPop ahub redRec p0r zp = true) :
    G.arity (G.zdart x0 zp) = qa.toNat := by
  obtain ⟨zi, pl, pr⟩ := zp
  cases zi
  case znil => simp [zrange, fitqa] at hqa
  case zhub =>
    simp only [zdart, zmove, zorg, arity_face_iterate, hx0]
    simp only [zrange] at hqa
    cases ahub <;> cases qa <;> simp_all [hubRange, fitqa]
  case zhubl => exact redPoplSpoke_fit hG hrec hx0 hfit hv hqa hred
  case zhatl =>
    rw [show G.arity (G.zdart x0 (.mk zhatl pl pr)) = G.arity (G.node (G.zorg x0 pl)) by
      simp only [zdart, zmove]; zgeo_goal]
    exact redPoplSpoke_fit hG hrec hx0 hfit hv hqa hred
  case zhubr | zhatr =>
    rw [show G.arity (G.zdart x0 (.mk _ pl pr)) = G.arity (G.edge (G.zorg x0 pl)) by
      simp only [zdart, zmove]; zgeo_goal]
    exact redPoprSpoke_fit hrec hx0 hfit hv hqa hred
  case zhat | zfan0l =>
    rw [show G.arity (G.zdart x0 (.mk _ pl pr)) = G.arity (G.locDart .hat (G.zorg x0 pl)) by
      simp only [zdart, zmove]; zgeo_goal]
    exact redPoprHat_fit hrec hx0 hfit hv hqa hred
  case zfan0r => exact redPoplHat_fit hG hrec hx0 hfit hv hqa hred
  case zfan1l => exact redPoplFan1l_fit hG hrec hx0 hfit hv hqa hred
  case zfan2l => exact redPoplFan2l_fit hG hrec hx0 hfit hv hqa hred
  case zfan3l => exact redPoplFan3l_fit hG hrec hx0 hfit hv hqa hred
  case zfan1r => exact redPoplFan1r_fit hG hrec hx0 hfit hv hqa hred
  case zfan2r => exact redPoplFan2r_fit hG hrec hx0 hfit hv hqa hred
  case zfan3r => exact redPoplFan3r_fit hG hrec hx0 hfit hv hqa hred

lemma valid_zstep (hl : p0l = rev p0r) (hfit : G.ExactFitp x0 p0r) {zp : Zpart}
    (hv : zp.Valid p0r) :
    (zstepL p0l p0r zp).Valid p0r ∧ (zstepR p0l p0r zp).Valid p0r ∧
      (zstepLt p0l p0r zp).Valid p0r ∧ (zstepRt p0l p0r zp).Valid p0r := by
  have hpos : 0 < p0r.size := by rw [← hfit.1]; exact arity_pos x0
  obtain ⟨zi, pl, pr⟩ := zp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cases zi <;>
    simp only [zstepL, zstepR, zstepLt, zstepRt] <;>
    first
    | exact valid_zshiftl hl _ hv
    | exact valid_zshiftr hl hpos _ hv
    | exact hv

lemma proper_of_fitqa {ahub : Qarity} {zp : Zpart} {qa : Qarity}
    (h : fitqa (zrange ahub zp) qa = true) : zp.proper = true := by
  obtain ⟨zi, pl, pr⟩ := zp
  cases zi <;> simp_all [zrange, fitqa, Zpart.proper]

lemma fitqzp_ask0_or_proper {ahub : Qarity} {zp : Zpart} {q : Question}
    (h : fitqzp ahub p0l p0r zp q = true) : q = .ask0 ∨ zp.proper = true := by
  cases q with
  | ask0 => exact .inl rfl
  | ask1 qa => exact .inr (proper_of_fitqa h)
  | askL qa ql | askR qa ql | askLR qa ql _ =>
    simp only [fitqzp] at h
    split at h
    · exact .inr (proper_of_fitqa ‹_›)
    · simp at h
  | askLL qa ql | askRR qa ql =>
    right
    simp only [fitqzp] at h
    split at h
    · obtain ⟨zi, pl, pr⟩ := zp
      have := proper_of_fitqa ‹_›
      cases zi <;> simp_all [zstepL, zstepR, Zpart.proper]
    · simp at h

lemma fitq_of_zPfit {ahub : Qarity} {zp : Zpart} {q : Question} {x : G.Dart}
    (hz : G.ZPfit x0 x zp) (hq : fitqzp ahub p0l p0r zp q = true) (h : G.Fitq (G.zdart x0 zp) q) :
    G.Fitq x q := by
  rcases fitqzp_ask0_or_proper hq with rfl | hp
  · rfl
  · rwa [← hz hp]

/-- Gonthier's `fitqzp_fit`: if the top values of the ranges of a valid zipper part fit the
question `q` and the recursive pops succeed, then `q` fits at the zipper dart. -/
lemma fitqzp_fit (hG : G.PlainCubicPentagonal) (hl : p0l = rev p0r) {ahub : Qarity}
    {redRec : Part → Bool} (hrec : RecSound G ahub redRec) (hx0 : G.arity x0 = ahub.toNat)
    (hfit : G.ExactFitp x0 p0r) (q : Question) {zp : Zpart}
    (hq : fitqzp ahub p0l p0r zp q = true) (hred : redPopqzp ahub redRec p0l p0r zp q = true)
    (hv : zp.Valid p0r) : G.Fitq (G.zdart x0 zp) q := by
  induction q generalizing zp with
  | ask0 => rfl
  | ask1 qa =>
    simp only [fitqzp, redPopqzp] at hq hred
    simp only [Fitq, flatq, walkq, List.map_cons, List.map_nil,
      redPop_fit hG hrec hx0 hfit hv hq hred]
  | askL qa ql ih =>
    simp only [fitqzp, redPopqzp, Bool.and_eq_true] at hq hred
    split at hq
    case isFalse => simp at hq
    case isTrue hqa =>
      have ha := redPop_fit hG hrec hx0 hfit hv hqa hred.1
      have hv' := (valid_zstep hl hfit hv).2.2.1
      have hz := zdart_zstepLt hG hl hfit (by rw [ha, fitqa_topqa hqa]) hv
      have := fitq_of_zPfit hz hq (ih hq hred.2 hv')
      simp only [Fitq, flatq, walkq, List.map_cons, ha] at this ⊢
      rw [this]
  | askR qa qr ih =>
    simp only [fitqzp, redPopqzp, Bool.and_eq_true] at hq hred
    split at hq
    case isFalse => simp at hq
    case isTrue hqa =>
      have ha := redPop_fit hG hrec hx0 hfit hv hqa hred.1
      have hv' := (valid_zstep hl hfit hv).2.2.2
      have hz := zdart_zstepRt hG hl hfit (by rw [ha, fitqa_topqa hqa]) hv
      have := fitq_of_zPfit hz hq (ih hq hred.2 hv')
      simp only [Fitq, flatq, walkq, List.map_cons, ha] at this ⊢
      rw [this]
  | askLR qa ql qr ihl ihr =>
    simp only [fitqzp, redPopqzp, Bool.and_eq_true] at hq hred
    split at hq
    case isFalse => simp at hq
    case isTrue hqa =>
      split at hq
      case isFalse => simp at hq
      case isTrue hql =>
        have ha := redPop_fit hG hrec hx0 hfit hv hqa hred.1.1
        have hvs := valid_zstep hl hfit hv
        have h1 := fitq_of_zPfit (zdart_zstepL hG hl hfit hv) hql (ihl hql hred.1.2 hvs.1)
        have h2 := fitq_of_zPfit (zdart_zstepR hG hl hfit hv) hq (ihr hq hred.2 hvs.2.1)
        simp only [Fitq, flatq, walkq, List.map_cons, List.map_append, ha] at h1 h2 ⊢
        rw [h1, h2]
  | askLL qa ql ih =>
    simp only [fitqzp, redPopqzp, Bool.and_eq_true] at hq hred
    split at hq
    case isFalse => simp at hq
    case isTrue hqa =>
      have hvs := valid_zstep hl hfit hv
      have hvs' := valid_zstep hl hfit hvs.1
      have ha := redPop_fit hG hrec hx0 hfit hvs.1 hqa hred.1
      have hz := zdart_zstepL hG hl hfit hv (proper_of_fitqa hqa)
      have := fitq_of_zPfit (zdart_zstepL hG hl hfit hvs.1) hq (ih hq hred.2 hvs'.1)
      rw [hz] at ha this
      simp only [Fitq, flatq, walkq, List.map_cons] at this ⊢
      rw [this, ← arity_face, face_edge_node, ha]
  | askRR qa qr ih =>
    simp only [fitqzp, redPopqzp, Bool.and_eq_true] at hq hred
    split at hq
    case isFalse => simp at hq
    case isTrue hqa =>
      have hvs := valid_zstep hl hfit hv
      have hvs' := valid_zstep hl hfit hvs.2.1
      have ha := redPop_fit hG hrec hx0 hfit hvs.2.1 hqa hred.1
      have hz := zdart_zstepR hG hl hfit hv (proper_of_fitqa hqa)
      have := fitq_of_zPfit (zdart_zstepR hG hl hfit hvs.2.1) hq (ih hq hred.2 hvs'.2.1)
      rw [hz] at ha this
      simp only [Fitq, flatq, walkq, List.map_cons] at this ⊢
      rw [this, ha]

/-- Gonthier's `red_qzt_leaf_fit`: if `redQztLeaf` succeeds on a leaf list, the list is not
empty and it fits at every dart whose node cycle the three zipper parts follow. -/
lemma redQztLeaf_fit (hG : G.PlainCubicPentagonal) (hl : p0l = rev p0r) {ahub : Qarity}
    {redRec : Part → Bool} (hrec : RecSound G ahub redRec) (hx0 : G.arity x0 = ahub.toNat)
    (hfit : G.ExactFitp x0 p0r) {zp1 zp2 zp3 : Zpart} {qtl : QuizTree}
    (h : redQztLeaf ahub redRec p0l p0r zp1 zp2 zp3 qtl = true) :
    qtl.proper = true ∧ ∀ x : G.Dart,
      G.ZPfit x0 (G.qstepR x) zp1 → zp1.Valid p0r →
      G.ZPfit x0 (G.qstepR (G.node x)) zp2 → zp2.Valid p0r →
      G.ZPfit x0 (G.qstepR (G.node (G.node x))) zp3 → zp3.Valid p0r → G.QztFitl x qtl := by
  refine ⟨by cases qtl <;> simp_all [redQztLeaf, QuizTree.proper], ?_⟩
  intro x h1 v1 h2 v2 h3 v3
  induction qtl with
  | leaf q1 q2 q3 t ih =>
    simp only [redQztLeaf] at h
    simp only [QztFitl]
    split at h
    case isFalse => exact .inr (ih h)
    case isTrue f3 =>
      split at h
      case isFalse => exact .inr (ih h)
      case isTrue f2 =>
        split at h
        case isFalse => exact .inr (ih h)
        case isTrue f1 =>
          simp only [Bool.and_eq_true] at h
          refine .inl ⟨?_, ?_, ?_⟩
          · exact fitq_of_zPfit h1 f1 (fitqzp_fit hG hl hrec hx0 hfit q1 f1 h.1.1 v1)
          · exact fitq_of_zPfit h2 f2 (fitqzp_fit hG hl hrec hx0 hfit q2 f2 h.1.2 v2)
          · exact fitq_of_zPfit h3 f3 (fitqzp_fit hG hl hrec hx0 hfit q3 f3 h.2 v3)
  | _ => simp [redQztLeaf] at h

end Zipper

end Hypermap

/-- **Embeddings of quiz trees** into a tree interface `R`: `embed` commutes with the lookups
(`getr`, `get1`, `truncate`, `proper`), and the leaf test of `R` at `embed q` is sound for `q`:
if it succeeds on three valid zipper parts, then `q` is not empty and fits (`QztFitl`) at every
dart whose node cycle the three zipper parts follow. -/
structure RedTree.Embeds {T : Type} (R : RedTree T) (embed : QuizTree → T) : Prop where
  getr (r : Prange) (q : QuizTree) : R.getr r (embed q) = embed (qztGetr r q)
  get1 (qa : Qarity) (q : QuizTree) : R.get1 qa (embed q) = embed (q.get1 qa)
  truncate (q : QuizTree) : R.truncate (embed q) = embed q.truncate
  proper (q : QuizTree) : R.proper (embed q) = q.proper
  leaf {G : Hypermap} (hG : G.PlainCubicPentagonal) {p0l p0r : Part} {x0 : G.Dart}
    {ahub : Qarity} {redRec : Part → Bool} (hl : p0l = rev p0r)
    (hrec : Hypermap.RecSound G ahub redRec) (hx0 : G.arity x0 = ahub.toNat)
    (hfit : G.ExactFitp x0 p0r) {zp1 zp2 zp3 : Zpart} {q : QuizTree}
    (h : R.leaf ahub redRec p0l p0r zp1 zp2 zp3 (embed q) = true) :
    q.proper = true ∧ ∀ x : G.Dart,
      G.ZPfit x0 (G.qstepR x) zp1 → zp1.Valid p0r →
      G.ZPfit x0 (G.qstepR (G.node x)) zp2 → zp2.Valid p0r →
      G.ZPfit x0 (G.qstepR (G.node (G.node x))) zp3 → zp3.Valid p0r → G.QztFitl x q

/-- The quiz trees embed into `quizRedTree` by the identity. -/
lemma quizRedTree_embeds : quizRedTree.Embeds id where
  getr _ _ := rfl
  get1 _ _ := rfl
  truncate _ := rfl
  proper _ := rfl
  leaf := fun hG _ _ _ _ _ hl hrec hx0 hfit _ _ _ _ h =>
    Hypermap.redQztLeaf_fit hG hl hrec hx0 hfit h

/-- Gonthier's `qzt_getr_fit`. -/
lemma qztGetr_fit {r : Prange} {qt1 : QuizTree} (h : (qztGetr r qt1).proper = true) :
    fitqa r (topqa r) = true ∧ qt1.get1 (topqa r) = qztGetr r qt1 ∧ qt1.proper = true := by
  cases qt1 <;> cases r <;> simp_all [qztGetr, QuizTree.proper, fitqa, topqa, QuizTree.get1]

namespace Hypermap

variable {G : Hypermap} {p0l p0r : Part} {x0 : G.Dart}

/-- Gonthier's `redpart_no_qzt_fitl`. -/
lemma not_qztFitl_get3 {qt : QuizTree} (hqt : ∀ y, ¬ G.QztFit y qt) {y : G.Dart}
    {qa1 qa2 qa3 : Qarity} (h1 : G.arity y = qa1.toNat) (h2 : G.arity (G.node y) = qa2.toNat)
    (h3 : G.arity (G.node (G.node y)) = qa3.toNat) : ¬ G.QztFitl y (qt.get3 qa1 qa2 qa3) := by
  intro h
  apply hqt y
  simpa [QztFit, h1, h2, h3, qarityOfNat_toNat] using h

/-- One leaf test of the search cannot succeed: the quiz it finds would fit the map. -/
lemma false_of_redQztLeaf {qt : QuizTree} (hqt : ∀ y, ¬ G.QztFit y qt) {zp1 zp2 zp3 : Zpart}
    {qa1 : Qarity} {r2 r3 : Prange} {T : QuizTree}
    (hT : qt.get1 qa1 = T)
    (hleaf : (qztGetr r3 (qztGetr r2 T)).proper = true ∧ ∀ x : G.Dart,
      G.ZPfit x0 (G.qstepR x) zp1 → zp1.Valid p0r →
      G.ZPfit x0 (G.qstepR (G.node x)) zp2 → zp2.Valid p0r →
      G.ZPfit x0 (G.qstepR (G.node (G.node x))) zp3 → zp3.Valid p0r →
        G.QztFitl x (qztGetr r3 (qztGetr r2 T)))
    (y : G.Dart) (h1 : G.ZPfit x0 (G.qstepR y) zp1) (v1 : zp1.Valid p0r)
    (h2 : G.ZPfit x0 (G.qstepR (G.node y)) zp2) (v2 : zp2.Valid p0r)
    (h3 : G.ZPfit x0 (G.qstepR (G.node (G.node y))) zp3) (v3 : zp3.Valid p0r)
    (a1 : G.arity y = qa1.toNat)
    (a2 : fitqa r2 (topqa r2) = true → G.arity (G.node y) = (topqa r2).toNat)
    (a3 : fitqa r3 (topqa r3) = true → G.arity (G.node (G.node y)) = (topqa r3).toNat) :
    False := by
  obtain ⟨hp, hfitl⟩ := hleaf
  obtain ⟨hf3, e3, hp2⟩ := qztGetr_fit hp
  obtain ⟨hf2, e2, -⟩ := qztGetr_fit hp2
  apply not_qztFitl_get3 hqt a1 (a2 hf2) (a3 hf3)
  rw [QuizTree.get3, hT, e2, e3]
  exact hfitl y h1 v1 h2 v2 h3 v3

end Hypermap

namespace Hypermap

variable {G : Hypermap}

section Zipper

variable {p0l p0r : Part} {x0 : G.Dart}

set_option hygiene false in
/-- Close a dart equation around the spoke `edge (zorg x0 pl)` of arity `A` (hypothesis `ha`),
trying both orientations of the spoke face. -/
local macro "zclose" A:num : tactic => `(tactic| first
  | (zgeo_goal; done)
  | (rw [← iterate_edge_node_of_arity (z := G.edge (G.zorg x0 pl)) (a := 2) (k := $A - 2)
      (by rw [ha])]; zgeo_goal; done)
  | (rw [← iterate_edge_node_of_arity (z := G.edge (G.zorg x0 pl)) (a := 3) (k := $A - 3)
      (by rw [ha])]; zgeo_goal; done)
  | (rw [← iterate_edge_node_of_arity (z := G.edge (G.zorg x0 pl)) (a := 4) (k := $A - 4)
      (by rw [ha])]; zgeo_goal; done)
  | (rw [← iterate_edge_node_of_arity (z := G.edge (G.zorg x0 pl)) (a := 5) (k := $A - 5)
      (by rw [ha])]; zgeo_goal; done)
  | (rw [← iterate_edge_node_of_arity (z := G.edge (G.zorg x0 pl)) (a := 6) (k := $A - 6)
      (by rw [ha])]; zgeo_goal; done)
  | ((try rw [hG.plain.node_face]); rw [iterate_edge_node_of_arity (z := G.edge (G.zorg x0 pl))
      (a := $A - 2) (k := 2) (by rw [ha])]; zgeo_goal; done)
  | ((try rw [hG.plain.node_face]); rw [iterate_edge_node_of_arity (z := G.edge (G.zorg x0 pl))
      (a := $A - 3) (k := 3) (by rw [ha])]; zgeo_goal; done)
  | ((try rw [hG.plain.node_face]); rw [iterate_edge_node_of_arity (z := G.edge (G.zorg x0 pl))
      (a := $A - 4) (k := 4) (by rw [ha])]; zgeo_goal; done)
  | ((try rw [hG.plain.node_face]); rw [iterate_edge_node_of_arity (z := G.edge (G.zorg x0 pl))
      (a := $A - 5) (k := 5) (by rw [ha])]; zgeo_goal; done))

/-- One step of the search fails at a valid zipper part (the core of Gonthier's
`not_red_zpart`). -/
lemma redZpartStep_eq_false {T : Type} {R : RedTree T} {embed : QuizTree → T}
    (hE : R.Embeds embed) (hG : G.PlainCubicPentagonal) (hl : p0l = rev p0r) {qt : QuizTree}
    (hqt : ∀ y, ¬ G.QztFit y qt) {ahub : Qarity} {redRec : Part → Bool}
    (hrec : RecSound G ahub redRec) (hx0 : G.arity x0 = ahub.toNat) (hfit : G.ExactFitp x0 p0r)
    {pl pr : Part} (hv : ZValid p0r pl pr) (hpr : 1 < pr.size) :
    redZpartStep R (embed qt) ahub redRec p0l p0r (.mk zhub pl pr) = false := by
  rw [Bool.eq_false_iff]
  intro hstep
  have hpos : 0 < p0r.size := by rw [← hfit.1]; exact arity_pos x0
  have hr := fitp_zorg hfit hv
  have hv1 : ZValid p0r (shiftPart pr pl) (drop 1 pr) := by
    have := valid_zshiftr hl hpos zhub (zp := .mk zhub pl pr) hv
    rwa [zshiftr_eq zhub zhub hpr] at this
  have Ezp1 : ∀ zi, G.zdart x0 (.mk zi (shiftPart pr pl) (drop 1 pr)) =
      G.zmove zi (G.face (G.zorg x0 pl)) := fun zi => by
    rw [← zshiftr_eq zhub zi hpr]; exact zdart_zshiftr hl hfit zi zhub hv
  have hax : G.arity (G.zorg x0 pl) = ahub.toNat := by
    rw [zorg, arity_face_iterate, hx0]
  simp only [redZpartStep, zshiftr_eq zhub zhub hpr] at hstep
  simp only [hE.getr, hE.get1, hE.truncate, hE.proper] at hstep
  split at hstep
  case isFalse => simp at hstep
  rename_i hsqt
  obtain ⟨hfs, hes, -⟩ := qztGetr_fit hsqt
  have hT : qt.get1 (topqa pr.getSpoke) = qztGetr pr.getSpoke qt.truncate := by
    rw [← QuizTree.get1_truncate (by rw [hes]; exact hsqt)]; exact hes
  split at hstep
  · rename_i hleaf
    simp only [Bool.and_eq_true] at hstep
    refine false_of_redQztLeaf hqt rfl (hE.leaf hG hl hrec hx0 hfit hleaf) (G.zorg x0 pl)
      (fun _ => by rw [Ezp1]; simp only [zmove]; zgeo_goal) hv1
      (fun _ => by rw [zdart_zshiftl hl hfit]; rfl) (valid_zshiftl hl _ hv)
      (fun _ => rfl) hv hax
      (fun hf => redPoplSpoke_fit hG hrec hx0 hfit hv hf hstep.2)
      (fun hf => by
        rw [← redPoprSpoke_fit hrec hx0 hfit hv hf hstep.1]; zgeo_goal)
  split at hstep
  · rename_i hleaf
    simp only [Bool.and_eq_true] at hstep
    obtain ⟨⟨hpH, hlS⟩, hpS⟩ := hstep
    obtain ⟨hp, -⟩ := hE.leaf hG hl hrec hx0 hfit hleaf
    obtain ⟨-, -, hp2⟩ := qztGetr_fit hp
    obtain ⟨hfsl, -, -⟩ := qztGetr_fit hp2
    have htopR : G.arity (G.zdart x0 (.mk zhatr pl pr)) =
        (topqa (zrange ahub (.mk zhatr pl pr))).toNat := by
      show _ = (topqa pr.getSpoke).toNat
      rw [← redPoprSpoke_fit hrec hx0 hfit hv hfs hpS]; simp only [zdart, zmove]; zgeo_goal
    have htopL : G.arity (G.zdart x0 (.mk zhatl pl pr)) =
        (topqa (zrange ahub (.mk zhatl pl pr))).toNat := by
      show _ = (topqa pl.getSpoke).toNat
      rw [← redPoplSpoke_fit hG hrec hx0 hfit hv hfsl hlS]; simp only [zdart, zmove]; zgeo_goal
    have hR := zdart_zstepRt hG hl hfit htopR hv
    simp only [zstepRt, zshiftr_eq _ _ hpr] at hR
    rw [show G.zdart x0 (.mk zhatr pl pr) = G.face^[2] (G.edge (G.zorg x0 pl)) by
      simp only [zdart, zmove]; zgeo_goal] at hR
    have hL := zdart_zstepLt hG hl hfit htopL hv
    simp only [zstepLt] at hL
    rw [show G.qstepL (G.zdart x0 (.mk zhatl pl pr)) =
        G.qstepR (G.node (G.node (G.face^[2] (G.edge (G.zorg x0 pl))))) by
      simp only [zdart, zmove]; zgeo_goal] at hL
    refine false_of_redQztLeaf hqt hT
        (hE.leaf hG hl hrec hx0 hfit hleaf) (G.face^[2] (G.edge (G.zorg x0 pl)))
      hR hv1 (fun _ => by simp only [zdart, zmove]; zgeo_goal) hv hL hv
      (by rw [arity_face_iterate]; exact redPoprSpoke_fit hrec hx0 hfit hv hfs hpS)
      (fun hf => by rw [← redPoplSpoke_fit hG hrec hx0 hfit hv hf hlS]; zgeo_goal)
      (fun hf => by rw [← redPoprHat_fit hrec hx0 hfit hv hf hpH]; zgeo_goal)
  have Dx1 : G.zorg x0 (shiftPart pr pl) = G.face (G.zorg x0 pl) := Ezp1 zhub
  rcases pr with _ | ⟨s, h, p⟩ | ⟨h, f1, p⟩ | ⟨h, f1, f2, p⟩ | ⟨h, f1, f2, f3, p⟩
  · simp [Part.size] at hpr
  · cases s <;> dsimp only at hstep <;> simp at hstep
    have ha : G.arity (G.edge (G.zorg x0 pl)) = _ := mem_pr55_eq hr.1
    obtain ⟨hleaf, hstep⟩ := hstep
    exact false_of_redQztLeaf hqt hT
        (hE.leaf hG hl hrec hx0 hfit hleaf)
        (G.face^[3] (G.edge (G.zorg x0 pl)))
        (fun _ => by rw [Ezp1]; simp only [zmove]; zclose 5) hv1
        (fun _ => by simp only [zdart, zmove]; zclose 5) hv
        (fun h => by simp [Zpart.proper] at h) hv1
        (by rw [arity_face_iterate, ha]; rfl)
        (fun hf => by rw [← redPoprHat_fit hrec hx0 hfit hv hf hstep.2]; zclose 5)
        (fun hf => by rw [← redPoprHat_fit hrec hx0 hfit hv1 hf hstep.1, Dx1]; zclose 5)
  · dsimp only at hstep
    have ha : G.arity (G.edge (G.zorg x0 pl)) = _ := mem_pr66_eq hr.1
    split at hstep
    · rename_i hleaf
      simp only [Bool.and_eq_true] at hstep
      exact false_of_redQztLeaf hqt hT
        (hE.leaf hG hl hrec hx0 hfit hleaf)
        (G.face^[3] (G.edge (G.zorg x0 pl)))
        (fun _ => by rw [Ezp1]; simp only [zmove]; zclose 6) hv1
        (fun _ => by simp only [zdart, zmove]; zclose 6) hv
        (fun h => by simp [Zpart.proper] at h) hv1
        (by rw [arity_face_iterate, ha]; rfl)
        (fun hf => by rw [← redPoprHat_fit hrec hx0 hfit hv hf hstep.2]; zclose 6)
        (fun hf => by
          rw [← redPoplFan1r_fit hG hrec hx0 hfit hv1 hf hstep.1, Ezp1]
          simp only [zmove]; zclose 6)
    split at hstep
    · rename_i hleaf
      simp only [Bool.and_eq_true] at hstep
      exact false_of_redQztLeaf hqt hT
        (hE.leaf hG hl hrec hx0 hfit hleaf)
        (G.face^[4] (G.edge (G.zorg x0 pl)))
        (fun _ => by rw [Ezp1]; simp only [zmove]; zclose 6) hv1
        (fun _ => by rw [Ezp1]; simp only [zmove]; zclose 6) hv1
        (fun h => by simp [Zpart.proper] at h) hv1
        (by rw [arity_face_iterate, ha]; rfl)
        (fun hf => by
          rw [← redPoplFan1r_fit hG hrec hx0 hfit hv1 hf hstep.2, Ezp1]
          simp only [zmove]; zclose 6)
        (fun hf => by rw [← redPoprHat_fit hrec hx0 hfit hv1 hf hstep.1, Dx1]; zclose 6)
    simp at hstep
  · dsimp only at hstep
    have ha : G.arity (G.edge (G.zorg x0 pl)) = _ := mem_pr77_eq hr.1
    split at hstep
    · rename_i hleaf
      simp only [Bool.and_eq_true] at hstep
      exact false_of_redQztLeaf hqt hT
        (hE.leaf hG hl hrec hx0 hfit hleaf)
        (G.face^[3] (G.edge (G.zorg x0 pl)))
        (fun _ => by rw [Ezp1]; simp only [zmove]; zclose 7) hv1
        (fun _ => by simp only [zdart, zmove]; zclose 7) hv
        (fun h => by simp [Zpart.proper] at h) hv1
        (by rw [arity_face_iterate, ha]; rfl)
        (fun hf => by rw [← redPoprHat_fit hrec hx0 hfit hv hf hstep.2]; zclose 7)
        (fun hf => by
          rw [← redPoplFan1r_fit hG hrec hx0 hfit hv1 hf hstep.1, Ezp1]
          simp only [zmove]; zclose 7)
    split at hstep
    · rename_i hleaf
      simp only [Bool.and_eq_true] at hstep
      exact false_of_redQztLeaf hqt hT
        (hE.leaf hG hl hrec hx0 hfit hleaf)
        (G.face^[4] (G.edge (G.zorg x0 pl)))
        (fun _ => by rw [Ezp1]; simp only [zmove]; zclose 7) hv1
        (fun _ => by rw [Ezp1]; simp only [zmove]; zclose 7) hv1
        (fun h => by simp [Zpart.proper] at h) hv1
        (by rw [arity_face_iterate, ha]; rfl)
        (fun hf => by
          rw [← redPoplFan1r_fit hG hrec hx0 hfit hv1 hf hstep.2, Ezp1]
          simp only [zmove]; zclose 7)
        (fun hf => by
          rw [← redPoplFan2r_fit hG hrec hx0 hfit hv1 hf hstep.1, Ezp1]
          simp only [zmove]; zclose 7)
    split at hstep
    · rename_i hleaf
      simp only [Bool.and_eq_true] at hstep
      exact false_of_redQztLeaf hqt hT
        (hE.leaf hG hl hrec hx0 hfit hleaf)
        (G.face^[5] (G.edge (G.zorg x0 pl)))
        (fun _ => by rw [Ezp1]; simp only [zmove]; zclose 7) hv1
        (fun _ => by rw [Ezp1]; simp only [zmove]; zclose 7) hv1
        (fun h => by simp [Zpart.proper] at h) hv1
        (by rw [arity_face_iterate, ha]; rfl)
        (fun hf => by
          rw [← redPoplFan2r_fit hG hrec hx0 hfit hv1 hf hstep.2, Ezp1]
          simp only [zmove]; zclose 7)
        (fun hf => by rw [← redPoprHat_fit hrec hx0 hfit hv1 hf hstep.1, Dx1]; zclose 7)
    simp at hstep
  · dsimp only at hstep
    have ha : G.arity (G.edge (G.zorg x0 pl)) = _ := mem_pr88_eq hr.1
    split at hstep
    · rename_i hleaf
      simp only [Bool.and_eq_true] at hstep
      exact false_of_redQztLeaf hqt hT
        (hE.leaf hG hl hrec hx0 hfit hleaf)
        (G.face^[3] (G.edge (G.zorg x0 pl)))
        (fun _ => by rw [Ezp1]; simp only [zmove]; zclose 8) hv1
        (fun _ => by simp only [zdart, zmove]; zclose 8) hv
        (fun h => by simp [Zpart.proper] at h) hv1
        (by rw [arity_face_iterate, ha]; rfl)
        (fun hf => by rw [← redPoprHat_fit hrec hx0 hfit hv hf hstep.2]; zclose 8)
        (fun hf => by
          rw [← redPoplFan1r_fit hG hrec hx0 hfit hv1 hf hstep.1, Ezp1]
          simp only [zmove]; zclose 8)
    split at hstep
    · rename_i hleaf
      simp only [Bool.and_eq_true] at hstep
      exact false_of_redQztLeaf hqt hT
        (hE.leaf hG hl hrec hx0 hfit hleaf)
        (G.face^[4] (G.edge (G.zorg x0 pl)))
        (fun _ => by rw [Ezp1]; simp only [zmove]; zclose 8) hv1
        (fun _ => by rw [Ezp1]; simp only [zmove]; zclose 8) hv1
        (fun h => by simp [Zpart.proper] at h) hv1
        (by rw [arity_face_iterate, ha]; rfl)
        (fun hf => by
          rw [← redPoplFan1r_fit hG hrec hx0 hfit hv1 hf hstep.2, Ezp1]
          simp only [zmove]; zclose 8)
        (fun hf => by
          rw [← redPoplFan2r_fit hG hrec hx0 hfit hv1 hf hstep.1, Ezp1]
          simp only [zmove]; zclose 8)
    split at hstep
    · rename_i hleaf
      simp only [Bool.and_eq_true] at hstep
      exact false_of_redQztLeaf hqt hT
        (hE.leaf hG hl hrec hx0 hfit hleaf)
        (G.face^[5] (G.edge (G.zorg x0 pl)))
        (fun _ => by rw [Ezp1]; simp only [zmove]; zclose 8) hv1
        (fun _ => by rw [Ezp1]; simp only [zmove]; zclose 8) hv1
        (fun h => by simp [Zpart.proper] at h) hv1
        (by rw [arity_face_iterate, ha]; rfl)
        (fun hf => by
          rw [← redPoplFan2r_fit hG hrec hx0 hfit hv1 hf hstep.2, Ezp1]
          simp only [zmove]; zclose 8)
        (fun hf => by
          rw [← redPoplFan3r_fit hG hrec hx0 hfit hv1 hf hstep.1, Ezp1]
          simp only [zmove]; zclose 8)
    split at hstep
    · rename_i hleaf
      simp only [Bool.and_eq_true] at hstep
      exact false_of_redQztLeaf hqt hT
        (hE.leaf hG hl hrec hx0 hfit hleaf)
        (G.face^[6] (G.edge (G.zorg x0 pl)))
        (fun _ => by rw [Ezp1]; simp only [zmove]; zclose 8) hv1
        (fun _ => by rw [Ezp1]; simp only [zmove]; zclose 8) hv1
        (fun h => by simp [Zpart.proper] at h) hv1
        (by rw [arity_face_iterate, ha]; rfl)
        (fun hf => by
          rw [← redPoplFan3r_fit hG hrec hx0 hfit hv1 hf hstep.2, Ezp1]
          simp only [zmove]; zclose 8)
        (fun hf => by rw [← redPoprHat_fit hrec hx0 hfit hv1 hf hstep.1, Dx1]; zclose 8)
    simp at hstep

lemma redZpartRec_eq_false {T : Type} {R : RedTree T} {embed : QuizTree → T}
    (hE : R.Embeds embed) (hG : G.PlainCubicPentagonal) (hl : p0l = rev p0r) {qt : QuizTree}
    (hqt : ∀ y, ¬ G.QztFit y qt) {ahub : Qarity} {redRec : Part → Bool}
    (hrec : RecSound G ahub redRec) (hx0 : G.arity x0 = ahub.toNat) (hfit : G.ExactFitp x0 p0r)
    (d : ℕ) {pl pr : Part} (hv : ZValid p0r pl pr) (hd : d < pr.size) :
    redZpartRec R (embed qt) ahub redRec p0l p0r (.mk zhub pl pr) d = false := by
  induction d generalizing pl pr with
  | zero => rfl
  | succ d ih =>
    have hpos : 0 < p0r.size := by rw [← hfit.1]; exact arity_pos x0
    have hv1 : ZValid p0r (shiftPart pr pl) (drop 1 pr) := by
      have := valid_zshiftr hl hpos zhub (zp := .mk zhub pl pr) hv
      rwa [zshiftr_eq zhub zhub (by omega)] at this
    simp only [redZpartRec, redZpartStep_eq_false hE hG hl hqt hrec hx0 hfit hv (by omega),
      Bool.false_eq_true, ↓reduceIte, zshiftr_eq zhub zhub (show 1 < pr.size by omega)]
    exact ih hv1 (by rw [Part.size_drop]; omega)

/-- Gonthier's `not_red_zpart`: the search step `redZpart` fails on a part that fits exactly at
a dart of arity `ahub`, when the recursive check is sound and no quiz of `qt` fits. -/
lemma redZpart_eq_false {T : Type} {R : RedTree T} {embed : QuizTree → T}
    (hE : R.Embeds embed) (hG : G.PlainCubicPentagonal) (hl : p0l = rev p0r) {qt : QuizTree}
    (hqt : ∀ y, ¬ G.QztFit y qt) {ahub : Qarity} {redRec : Part → Bool}
    (hrec : RecSound G ahub redRec) (hx0 : G.arity x0 = ahub.toNat) (hfit : G.ExactFitp x0 p0r) :
    redZpart R (embed qt) ahub redRec p0l p0r = false := by
  have hsz : p0r.size = ahub.toNat := by rw [← hfit.1, hx0]
  have hpos : 0 < p0l.size := by rw [hl, Part.size_rev, hsz, ← hx0]; exact arity_pos x0
  apply redZpartRec_eq_false hE hG hl hqt hrec hx0 hfit _ (zValid_initl hl)
  rcases p0l with _ | ⟨s, h, q⟩ | ⟨h, f1, q⟩ | ⟨h, f1, f2, q⟩ | ⟨h, f1, f2, f3, q⟩
  · simp [Part.size] at hpos
  all_goals simp only [shiftPart, Part.take, Part.cat, Part.size]; omega

end Zipper

end Hypermap

/-- **Soundness of the search over a tree interface**: if the quiz trees embed into `R` by
`embed`, then in a plain cubic pentagonal map in which no quiz of `qt` fits, no dart fits exactly a
part accepted by `redpartWith R (embed qt)`. -/
theorem no_fit_redpartWith {T : Type} {R : RedTree T} {embed : QuizTree → T}
    (hE : R.Embeds embed) {qt : QuizTree} {G : Hypermap} (hG : G.PlainCubicPentagonal)
    (hqt : ∀ y, ¬ G.QztFit y qt) {p : Part} (hp : redpartWith R (embed qt) p = true)
    (x : G.Dart) : ¬ G.ExactFitp x p := by
  intro hx
  simp only [redpartWith, Bool.and_eq_true] at hp
  obtain ⟨hsz, hloop⟩ := hp
  have hsz' : p.size = (qarityOfNat p.size).toNat := Nat.eq_of_beq_eq_true hsz
  have key : ∀ d, Hypermap.RecSound G (qarityOfNat p.size)
      (redpartLoop R (embed qt) (qarityOfNat p.size) d) := by
    intro d
    induction d with
    | zero => intro _ _ _ _; rfl
    | succ d ih =>
      intro y p' hy hfit'
      exact Hypermap.redZpart_eq_false hE hG rfl hqt ih hy hfit'
  rw [key _ x p (by rw [hx.1, ← hsz']) hx] at hloop
  exact Bool.false_ne_true hloop

/-- **Soundness of the part reducibility check** (Gonthier's `no_fit_redpart`): in a plain cubic
pentagonal map in which no quiz of `qt` fits, no dart fits exactly a part accepted by
`redpart qt`. -/
theorem no_fit_redpart {qt : QuizTree} {G : Hypermap} (hG : G.PlainCubicPentagonal)
    (hqt : ∀ y, ¬ G.QztFit y qt) {p : Part} (hp : redpart qt p = true) (x : G.Dart) :
    ¬ G.ExactFitp x p :=
  no_fit_redpartWith quizRedTree_embeds hG hqt hp x

/-! ### Soundness of the bucketed search -/

lemma mem_groupByKey {α β : Type} {f : α → Option ℕ} {g : List α → β} {l : List α} {k : ℕ}
    {v : β} (h : (k, v) ∈ groupByKey f g l) : ∃ c : List α, (∀ a ∈ c, a ∈ l) ∧ v = g c := by
  simp only [groupByKey, List.mem_filterMap] at h
  obtain ⟨k', -, hk'⟩ := h
  split_ifs at hk' with hc
  cases hk'
  exact ⟨_, fun a ha => (List.mem_filter.1 ha).1, rfl⟩

lemma mem_bucketize {l : List QuizTriple} {e3 : ℕ × QuizBuckets2} (h3 : e3 ∈ bucketize l)
    {e2 : ℕ × QuizBuckets1} (h2 : e2 ∈ e3.2) {e1 : ℕ × List QuizTriple} (h1 : e1 ∈ e2.2)
    {t : QuizTriple} (ht : t ∈ e1.2) : t ∈ l := by
  obtain ⟨c3, hc3, e3eq⟩ := mem_groupByKey (k := e3.1) (v := e3.2) h3
  rw [e3eq] at h2
  obtain ⟨c2, hc2, e2eq⟩ := mem_groupByKey (k := e2.1) (v := e2.2) h2
  rw [e2eq] at h1
  obtain ⟨c1, hc1, e1eq⟩ := mem_groupByKey (k := e1.1) (v := e1.2) h1
  rw [e1eq] at ht
  exact hc3 _ (hc2 _ (hc1 _ ht))

namespace Hypermap

variable {G : Hypermap}

lemma qztFitl_of_mem_chainList {x : G.Dart} {q : QuizTree} {t : QuizTriple}
    (ht : t ∈ chainList q) (h1 : G.Fitq (G.qstepR x) t.1)
    (h2 : G.Fitq (G.qstepR (G.node x)) t.2.1) (h3 : G.Fitq (G.qstepR (G.node (G.node x))) t.2.2) :
    G.QztFitl x q := by
  induction q with
  | leaf q1 q2 q3 r ih =>
    simp only [chainList, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact .inl ⟨h1, h2, h3⟩
    · exact .inr (ih ht)
  | _ => simp [chainList] at ht

section Zipper

variable {p0l p0r : Part} {x0 : G.Dart}

/-- Soundness of the bucketed leaf test: if `redQztLeafB` succeeds on the bucketed tree of `q`,
then `q` is a leaf list that fits at every dart whose node cycle the three zipper parts follow. -/
lemma redQztLeafB_fit (hG : G.PlainCubicPentagonal) (hl : p0l = rev p0r) {ahub : Qarity}
    {redRec : Part → Bool} (hrec : RecSound G ahub redRec) (hx0 : G.arity x0 = ahub.toNat)
    (hfit : G.ExactFitp x0 p0r) {zp1 zp2 zp3 : Zpart} {q : QuizTree}
    (h : redQztLeafB ahub redRec p0l p0r zp1 zp2 zp3 (toB q) = true) :
    q.proper = true ∧ ∀ x : G.Dart,
      G.ZPfit x0 (G.qstepR x) zp1 → zp1.Valid p0r →
      G.ZPfit x0 (G.qstepR (G.node x)) zp2 → zp2.Valid p0r →
      G.ZPfit x0 (G.qstepR (G.node (G.node x))) zp3 → zp3.Valid p0r → G.QztFitl x q := by
  cases q with
  | leaf q1 q2 q3 r =>
    refine ⟨rfl, fun x h1 v1 h2 v2 h3 v3 => ?_⟩
    simp only [toB, redQztLeafB, List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨e3, he3, -, e2, he2, -, e1, he1, -, t, ht, htest⟩ := h
    have hmem := mem_bucketize he3 he2 he1 ht
    simp only [testTriple, Bool.and_eq_true] at htest
    obtain ⟨⟨⟨f3, f2⟩, f1⟩, ⟨p1, p2⟩, p3⟩ := htest
    exact qztFitl_of_mem_chainList hmem
      (fitq_of_zPfit h1 f1 (fitqzp_fit hG hl hrec hx0 hfit _ f1 p1 v1))
      (fitq_of_zPfit h2 f2 (fitqzp_fit hG hl hrec hx0 hfit _ f2 p2 v2))
      (fitq_of_zPfit h3 f3 (fitqzp_fit hG hl hrec hx0 hfit _ f3 p3 v3))
  | _ => simp [toB, redQztLeafB] at h

end Zipper

end Hypermap

lemma BTree.get1_toB (qa : Qarity) (q : QuizTree) : (toB q).get1 qa = toB (q.get1 qa) := by
  induction q with
  | hubNode t58 t9 t10 t11 ih58 =>
    cases qa <;> simp only [toB, BTree.get1, QuizTree.get1, ih58]
  | node t5 t6 t7 t8 => cases qa <;> rfl
  | _ => rfl

/-- The quiz trees embed into the bucketed trees `bRedTree` by `toB`. -/
lemma bRedTree_embeds : bRedTree.Embeds toB where
  getr r q := by cases q <;> cases r <;> rfl
  get1 qa q := BTree.get1_toB qa q
  truncate q := by
    cases q with
    | hubNode a b c d => cases a <;> rfl
    | _ => rfl
  proper q := by cases q <;> rfl
  leaf := fun hG _ _ _ _ _ hl hrec hx0 hfit _ _ _ _ h =>
    Hypermap.redQztLeafB_fit hG hl hrec hx0 hfit h

/-- **Soundness of the bucketed part reducibility check**: in a plain cubic pentagonal map in
which no quiz of `qt` fits, no dart fits exactly a part accepted by `redpartB (toB qt)`. -/
theorem no_fit_redpartB {qt : QuizTree} {G : Hypermap} (hG : G.PlainCubicPentagonal)
    (hqt : ∀ y, ¬ G.QztFit y qt) {p : Part} (hp : redpartB (toB qt) p = true) (x : G.Dart) :
    ¬ G.ExactFitp x p :=
  no_fit_redpartWith bRedTree_embeds hG hqt hp x

end MetaMathlibExt.FourColor
