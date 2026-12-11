/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/part.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.GeometryLemmas

/-!
# Parts: patterns for local matching in maps

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`part.v`).

A *part* specifies ranges of face arities in the second neighbourhood of a dart `x`, the *hub*
being the face of `x`. A part is a sequence of *subparts*, listed counterclockwise around the hub.
Each subpart has a *spoke* (a face adjacent to the hub; the first spoke is the face of `edge x`),
a *hat* (the face adjacent to this spoke and the previous one, other than the hub) and *fans* (the
faces adjacent only to the spoke). Parts drive the whole unavoidability check: they encode the
discharging rules of Robertson, Sanders, Seymour and Thomas, enumerate second neighbourhoods, and
are matched against the reducible configurations.

All the operations on parts are computable and are evaluated by the kernel in the presentation
checks; the matching semantics (`Hypermap.fitp`) is stated for hypermaps.

## Main definitions

* `Prange`: the fifteen arity ranges `[lo, hi] ⊆ {5, …, 8, 9+}`, with `hi = 9` meaning unbounded.
* `PartRel`: the outcome `disjoint`, `straddle` or `subset` of a set comparison.
* `Part`: parts and part sectors (`nil`, `cons`, and `cons6`, `cons7`, `cons8` for a subpart with
  a fixed spoke arity and known fans).
* `cmpPart`, `meetPart`, `splitPart`, `Part.rot`, `Part.mirror`, `Part.converse`: comparison,
  intersection, refinement, rotation, reflection and converse of parts.
* `Hypermap.fitp`, `Hypermap.ExactFitp`: a dart fits a part (sector), exactly at the hub.
* `Hypermap.invFace2`: the dart `face⁻² x` of a plain cubic map, the new hub of a converse part.

## Main statements

* `Hypermap.exactFitp_mirror`, `Hypermap.exactFitp_mirror_of_sym`: fitting a mirror image.
* `Hypermap.tightFitp_converse`: fitting a converse part.

## References

* G. Gonthier, *Formal proof — the four-color theorem*, Notices Amer. Math. Soc. 55 (2008).
* N. Robertson, D. P. Sanders, P. D. Seymour, R. Thomas, *The four-colour theorem*, J. Combin.
  Theory Ser. B 70 (1997), 2–44.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- **Arity ranges** (Gonthier's `prange`): the constructor `prMN` stands for the range `[M, N]`
of face arities, where `N = 9` means unbounded, so `pr59` is the free range of a pentagonal map. -/
inductive Prange
  /-- The range `{5}`. -/
  | pr55
  /-- The range `{6}`. -/
  | pr66
  /-- The range `{7}`. -/
  | pr77
  /-- The range `{8}`. -/
  | pr88
  /-- The range `[9, ∞)`. -/
  | pr99
  /-- The range `[5, 6]`. -/
  | pr56
  /-- The range `[6, 7]`. -/
  | pr67
  /-- The range `[7, 8]`. -/
  | pr78
  /-- The range `[8, ∞)`. -/
  | pr89
  /-- The range `[5, 7]`. -/
  | pr57
  /-- The range `[6, 8]`. -/
  | pr68
  /-- The range `[7, ∞)`. -/
  | pr79
  /-- The range `[5, 8]`. -/
  | pr58
  /-- The range `[6, ∞)`. -/
  | pr69
  /-- The range `[5, ∞)`. -/
  | pr59
  deriving DecidableEq, Repr, Inhabited

namespace Prange

/-- The lower bound `M` of the range `prMN`. -/
def lo : Prange → ℕ
  | pr55 => 5 | pr66 => 6 | pr77 => 7 | pr88 => 8 | pr99 => 9
  | pr56 => 5 | pr67 => 6 | pr78 => 7 | pr89 => 8
  | pr57 => 5 | pr68 => 6 | pr79 => 7
  | pr58 => 5 | pr69 => 6
  | pr59 => 5

/-- The upper bound `N` of the range `prMN` (`9` meaning unbounded). -/
def hi : Prange → ℕ
  | pr55 => 5 | pr66 => 6 | pr77 => 7 | pr88 => 8 | pr99 => 9
  | pr56 => 6 | pr67 => 7 | pr78 => 8 | pr89 => 9
  | pr57 => 7 | pr68 => 8 | pr79 => 9
  | pr58 => 8 | pr69 => 9
  | pr59 => 9

/-- The range with bounds `[m, n]` for `5 ≤ m ≤ n ≤ 9`, and `pr59` for any other pair. -/
def ofBounds : ℕ → ℕ → Prange
  | 5, 5 => pr55 | 6, 6 => pr66 | 7, 7 => pr77 | 8, 8 => pr88 | 9, 9 => pr99
  | 5, 6 => pr56 | 6, 7 => pr67 | 7, 8 => pr78 | 8, 9 => pr89
  | 5, 7 => pr57 | 6, 8 => pr68 | 7, 9 => pr79
  | 5, 8 => pr58 | 6, 9 => pr69
  | _, _ => pr59

/-- **Range membership** (Gonthier's `mem_range`): `r.mem n` holds when `r.lo ≤ n` and either
`r.hi = 9` (unbounded) or `n ≤ r.hi`. -/
def mem (r : Prange) (n : ℕ) : Bool :=
  decide (r.lo ≤ n) && (decide (r.hi = 9) || decide (n ≤ r.hi))

end Prange

/-- **Part comparison outcomes** (Gonthier's `part_rel`): `disjoint`, `straddle` or `subset`;
`straddle` covers every case that is neither a containment nor a disjointness. -/
inductive PartRel
  /-- The two sets are disjoint. -/
  | disjoint
  /-- Neither containment nor disjointness is known. -/
  | straddle
  /-- The first set is contained in the second. -/
  | subset
  deriving DecidableEq, Repr, Inhabited

/-- `notPsubset c` weakens `subset` to `straddle` and keeps the other outcomes. -/
def notPsubset : PartRel → PartRel
  | .subset => .straddle
  | c => c

/-- **Product comparison** (Gonthier's `meet_prel`): the relation between `A × A'` and `B × B'`
when `A, B` compare as `c` and `A', B'` as `c'`: `disjoint` if `c` is, `c'` if `c` is `subset`,
and `notPsubset c'` if `c` is `straddle`. -/
def meetPrel : PartRel → PartRel → PartRel
  | .disjoint, _ => .disjoint
  | .subset, c' => c'
  | .straddle, c' => notPsubset c'

open Prange

/-- **Range comparison** (Gonthier's `cmp_range`): `cmpRange r r'` is `subset` when
`r'.lo ≤ r.lo` and `r.hi ≤ r'.hi`, `disjoint` when `r.hi < r'.lo` or `r'.hi < r.lo`, and
`straddle` otherwise. -/
def cmpRange (r r' : Prange) : PartRel :=
  if Nat.ble r'.lo r.lo && Nat.ble r.hi r'.hi then .subset
  else if Nat.blt r.hi r'.lo || Nat.blt r'.hi r.lo then .disjoint
  else .straddle

/-- **Range intersection** (Gonthier's `meet_range`): the range
`[max r.lo r'.lo, min r.hi r'.hi]`, for ranges that are not disjoint. -/
def meetRange (r r' : Prange) : Prange :=
  ofBounds (max r.lo r'.lo) (min r.hi r'.hi)

/-- **Parts and part sectors** (Gonthier's `part`): a sequence of subparts. `cons s h p` adds a
subpart with spoke range `s`, hat range `h` and no known fans; `cons6 h f₁ p`, `cons7 h f₁ f₂ p`
and `cons8 h f₁ f₂ f₃ p` add a subpart whose spoke has arity exactly `6`, `7` or `8` and whose
`1`, `2` or `3` fans have the given ranges. -/
inductive Part
  /-- The empty sector. -/
  | nil
  /-- A subpart with spoke range `spk`, hat range `hat` and no known fans. -/
  | cons (spk hat : Prange) (p : Part)
  /-- A subpart with a hexagonal spoke, hat range `hat` and fan range `fan1`. -/
  | cons6 (hat fan1 : Prange) (p : Part)
  /-- A subpart with a heptagonal spoke, hat range `hat` and fan ranges `fan1`, `fan2`. -/
  | cons7 (hat fan1 fan2 : Prange) (p : Part)
  /-- A subpart with an octagonal spoke, hat range `hat` and fan ranges `fan1`, `fan2`, `fan3`. -/
  | cons8 (hat fan1 fan2 fan3 : Prange) (p : Part)
  deriving DecidableEq, Repr, Inhabited

/-- **Subpart locations** (Gonthier's `subpart_loc`): the spoke, the hat, or the first, second or
third fan of a subpart. -/
inductive SubpartLoc
  /-- The spoke face. -/
  | spoke
  /-- The hat face. -/
  | hat
  /-- The first fan. -/
  | fan1
  /-- The second fan. -/
  | fan2
  /-- The third fan. -/
  | fan3
  deriving DecidableEq, Repr

namespace Part

/-- `pconsS s p = cons s pr59 p`: a subpart with spoke range `s` and a free hat. -/
def pconsS (s : Prange) : Part → Part := cons s pr59

/-- `pcons_ n`: the part of `n` free subparts, `cons pr59 pr59` iterated `n` times on `nil`. -/
def pcons_ : ℕ → Part
  | 0 => nil
  | n + 1 => cons pr59 pr59 (pcons_ n)

/-- **Part size** (Gonthier's `size_part`): the number of subparts. -/
def size : Part → ℕ
  | nil => 0
  | cons _ _ p => p.size + 1
  | cons6 _ _ p => p.size + 1
  | cons7 _ _ _ p => p.size + 1
  | cons8 _ _ _ _ p => p.size + 1

/-- `drop n p`: the sector left after dropping the first `n` subparts of `p`. -/
def drop : ℕ → Part → Part
  | n + 1, cons _ _ p => drop n p
  | n + 1, cons6 _ _ p => drop n p
  | n + 1, cons7 _ _ _ p => drop n p
  | n + 1, cons8 _ _ _ _ p => drop n p
  | _, p => p

/-- `take n p`: the sector of the first `n` subparts of `p`. -/
def take : ℕ → Part → Part
  | n + 1, cons s h p => cons s h (take n p)
  | n + 1, cons6 h f1 p => cons6 h f1 (take n p)
  | n + 1, cons7 h f1 f2 p => cons7 h f1 f2 (take n p)
  | n + 1, cons8 h f1 f2 f3 p => cons8 h f1 f2 f3 (take n p)
  | _, _ => nil

/-- `cat p q`: the concatenation of the sectors `p` and `q`. -/
def cat : Part → Part → Part
  | cons s h p, q => cons s h (cat p q)
  | cons6 h f1 p, q => cons6 h f1 (cat p q)
  | cons7 h f1 f2 p, q => cons7 h f1 f2 (cat p q)
  | cons8 h f1 f2 f3 p, q => cons8 h f1 f2 f3 (cat p q)
  | nil, q => q

/-- `rot n p = cat (drop n p) (take n p)`: the part `p` rotated by `n` subparts. -/
def rot (n : ℕ) (p : Part) : Part := cat (drop n p) (take n p)

/-- `catrev p q`: the subparts of `p` in reverse order, followed by `q`. -/
def catrev : Part → Part → Part
  | nil, q => q
  | cons s h p, q => catrev p (cons s h q)
  | cons6 h f1 p, q => catrev p (cons6 h f1 q)
  | cons7 h f1 f2 p, q => catrev p (cons7 h f1 f2 q)
  | cons8 h f1 f2 f3 p, q => catrev p (cons8 h f1 f2 f3 q)

/-- `rev p = catrev p nil`: the subparts of `p` in reverse order (not a mirror image). -/
def rev (p : Part) : Part := catrev p nil

/-- The spoke range of the first subpart: `s` for `cons s _ _`, `pr66`, `pr77`, `pr88` for the
fan forms, and `pr59` for `nil`. -/
def getSpoke : Part → Prange
  | cons s _ _ => s
  | cons6 _ _ _ => pr66
  | cons7 _ _ _ _ => pr77
  | cons8 _ _ _ _ _ => pr88
  | nil => pr59

/-- The hat range of the first subpart, defaulting to `h0` for `nil`. -/
def nextHat (h0 : Prange) : Part → Prange
  | nil => h0
  | cons _ h _ => h
  | cons6 h _ _ => h
  | cons7 h _ _ _ => h
  | cons8 h _ _ _ _ => h

/-- The hat range of the first subpart, `nextHat pr59`. -/
def getHat (p : Part) : Prange := nextHat pr59 p

/-- The first fan range of the first subpart, counting counterclockwise (`pr59` if unknown). -/
def getFan1r : Part → Prange
  | cons6 _ f1 _ => f1
  | cons7 _ f1 _ _ => f1
  | cons8 _ f1 _ _ _ => f1
  | _ => pr59

/-- The second fan range of the first subpart, counting counterclockwise (`pr59` if unknown). -/
def getFan2r : Part → Prange
  | cons7 _ _ f2 _ => f2
  | cons8 _ _ f2 _ _ => f2
  | _ => pr59

/-- The third fan range of the first subpart, counting counterclockwise (`pr59` if unknown). -/
def getFan3r : Part → Prange
  | cons8 _ _ _ f3 _ => f3
  | _ => pr59

/-- The first fan range of the first subpart, counting clockwise (`pr59` if unknown). -/
def getFan1l : Part → Prange
  | cons6 _ f1 _ => f1
  | cons7 _ _ f2 _ => f2
  | cons8 _ _ _ f3 _ => f3
  | _ => pr59

/-- The second fan range of the first subpart, counting clockwise (`pr59` if unknown). -/
def getFan2l : Part → Prange
  | cons7 _ f1 _ _ => f1
  | cons8 _ _ f2 _ _ => f2
  | _ => pr59

/-- The third fan range of the first subpart, counting clockwise (`pr59` if unknown). -/
def getFan3l : Part → Prange
  | cons8 _ f1 _ _ _ => f1
  | _ => pr59

/-- Accumulating loop of `mirror`: subparts are reversed onto `rp`, each taking the hat of its
successor (`h0` for the last one) and its fans in reverse order. -/
def mirrorRec (h0 : Prange) : Part → Part → Part
  | rp, nil => rp
  | rp, cons s _ p => mirrorRec h0 (cons s (nextHat h0 p) rp) p
  | rp, cons6 _ f1 p => mirrorRec h0 (cons6 (nextHat h0 p) f1 rp) p
  | rp, cons7 _ f1 f2 p => mirrorRec h0 (cons7 (nextHat h0 p) f2 f1 rp) p
  | rp, cons8 _ f1 f2 f3 p => mirrorRec h0 (cons8 (nextHat h0 p) f3 f2 f1 rp) p

/-- **Mirror image** (Gonthier's `mirror_part`): the reflection of `p` across its first spoke,
`mirrorRec (getHat p) nil p`. -/
def mirror (p : Part) : Part := mirrorRec (getHat p) nil p

/-- First two subparts of the converse part (Gonthier's `conv_part12`). -/
def convPart12 : Part → Prange × (Part → Part)
  | cons s2 s1 (cons h23 f2 _) =>
    match f2, s2 with
    | pr59, _ => (h23, fun q => pconsS s1 (pconsS s2 q))
    | _, pr55 => (h23, fun q => pconsS s1 (cons pr55 f2 q))
    | _, pr66 => (h23, fun q => pconsS s1 (cons6 pr59 f2 q))
    | _, pr77 => (h23, fun q => pconsS s1 (cons7 pr59 pr59 f2 q))
    | _, _ => (pr59, fun _ => nil)
  | cons6 s1 h12 (cons h23 f21 _) => (h23, fun q => pconsS s1 (cons6 h12 f21 q))
  | cons7 s1 h12 f21 (cons h23 f22 _) => (h23, fun q => pconsS s1 (cons7 h12 f21 f22 q))
  | _ => (pr59, fun _ => nil)

/-- Third subpart of the converse part (Gonthier's `conv_part3`). -/
def convPart3 (h23 : Prange) : Part → Part → Part
  | nil => cons pr55 h23
  | cons _ _ nil => cons pr66 h23
  | cons f31 _ (cons f32 _ nil) =>
    match f31, f32 with
    | pr59, pr59 => cons pr77 h23
    | _, _ => cons7 h23 f31 f32
  | cons f31 _ (cons f32 _ (cons f33 _ nil)) => cons8 h23 f31 f32 f33
  | _ => fun _ => nil

/-- Fourth subpart of the converse part (Gonthier's `conv_part4`). -/
def convPart4 : Part → Prange × (Part → Part)
  | cons h34 _ (cons s4 f41 _) =>
    match f41, s4 with
    | pr59, _ => (pr59, cons s4 h34)
    | _, pr55 => (f41, cons pr55 h34)
    | _, pr66 => (pr59, cons6 h34 f41)
    | _, pr77 => (pr59, cons7 h34 f41 pr59)
    | _, _ => (pr59, fun _ => nil)
  | cons h34 _ (cons6 f41 h45 _) => (h45, cons6 h34 f41)
  | cons h34 _ (cons7 f41 f42 h45 _) => (h45, cons7 h34 f41 f42)
  | _ => (pr59, fun _ => nil)

/-- Fifth subpart of the converse part (Gonthier's `conv_part5`). -/
def convPart5 (h45 : Prange) : Part → Prange × Part
  | cons u s5 _ => (u, cons s5 h45 nil)
  | cons7 s5 s6 s7 _ => (pr77, cons s5 h45 (pconsS s6 (pconsS s7 nil)))
  | _ => (pr59, nil)

/-- **Converse part** (Gonthier's `converse_part`): the reflection of `p` along its third spoke,
as a range for the new hub and a sector whose first spoke is the first hat of `p`. It is an
over-approximation, computed from `convPart4`, `convPart5`, `convPart12` and `convPart3`. -/
def converse (p : Part) : Prange × Part :=
  let a := convPart4 p
  let b := convPart5 a.1 (drop 2 p)
  let c := convPart12 (drop 3 p)
  let q3 := convPart3 c.1 (drop 5 p)
  (b.1, c.2 (q3 (a.2 b.2)))

end Part

open _root_.MetaMathlibExt.FourColor.Part

/-- `prangeLo k` is the range `[5, k]` for `5 ≤ k ≤ 8`, and `pr59` otherwise. -/
def prangeLo : ℕ → Prange
  | 5 => pr55 | 6 => pr56 | 7 => pr57 | 8 => pr58 | _ => pr59

/-- `prangeHi k` is the range `[k + 1, 9]` for `5 ≤ k ≤ 8`, and `pr59` otherwise. -/
def prangeHi : ℕ → Prange
  | 5 => pr69 | 6 => pr79 | 7 => pr89 | 8 => pr99 | _ => pr59

/-- **Splittable range** (Gonthier's `good_rsplit`): `r` straddles `[5, k]`, that is
`cmpRange r (prangeLo k) = straddle`. -/
def goodRsplit (k : ℕ) (r : Prange) : Bool :=
  match cmpRange r (prangeLo k) with
  | .straddle => true
  | _ => false

/-- **Range split** (Gonthier's `split_range`): `r ∩ [5, k]` if `lo`, and `r ∩ [k + 1, 9]`
otherwise. -/
def splitRange (k : ℕ) (lo : Bool) (r : Prange) : Prange :=
  meetRange ((if lo then prangeLo else prangeHi) k) r

open SubpartLoc in
/-- The splittability test at location `i` of the first subpart of `q` (see `goodSplit`). -/
def goodSplitSub (i : SubpartLoc) (k : ℕ) (q : Part) : Bool :=
  match i, q with
  | spoke, cons s _ _ => goodRsplit k s
  | hat, cons _ h _ => goodRsplit k h
  | hat, cons6 h _ _ => goodRsplit k h
  | hat, cons7 h _ _ _ => goodRsplit k h
  | hat, cons8 h _ _ _ _ => goodRsplit k h
  | fan1, cons6 _ f1 _ => goodRsplit k f1
  | fan1, cons pr66 _ _ => goodRsplit k pr59
  | fan1, cons7 _ f1 _ _ => goodRsplit k f1
  | fan1, cons pr77 _ _ => goodRsplit k pr59
  | fan1, cons8 _ f1 _ _ _ => goodRsplit k f1
  | fan1, cons pr88 _ _ => goodRsplit k pr59
  | fan2, cons7 _ _ f2 _ => goodRsplit k f2
  | fan2, cons pr77 _ _ => goodRsplit k pr59
  | fan2, cons8 _ _ f2 _ _ => goodRsplit k f2
  | fan2, cons pr88 _ _ => goodRsplit k pr59
  | fan3, cons8 _ _ _ f3 _ => goodRsplit k f3
  | fan3, cons pr88 _ _ => goodRsplit k pr59
  | _, _ => false

/-- **Good split** (Gonthier's `good_split`): the range at location `i` of subpart `j` of `p`
straddles `[5, k]` (`goodSplitSub i k (drop j p)`); a fan location requires a known spoke arity
large enough to have that fan. -/
def goodSplit (i : SubpartLoc) (j k : ℕ) (p : Part) : Bool := goodSplitSub i k (drop j p)

open SubpartLoc in
/-- The split of the range at location `i` of the first subpart of `q` (see `splitPart`). -/
def splitSub (i : SubpartLoc) (k : ℕ) (lo : Bool) (q : Part) : Part :=
  let sr := splitRange k lo
  match i, q with
  | spoke, cons s h p' => cons (sr s) h p'
  | hat, cons s h p' => cons s (sr h) p'
  | hat, cons6 h f1 p' => cons6 (sr h) f1 p'
  | hat, cons7 h f1 f2 p' => cons7 (sr h) f1 f2 p'
  | hat, cons8 h f1 f2 f3 p' => cons8 (sr h) f1 f2 f3 p'
  | fan1, cons6 h f1 p' => cons6 h (sr f1) p'
  | fan1, cons pr66 h p' => cons6 h (sr pr59) p'
  | fan1, cons7 h f1 f2 p' => cons7 h (sr f1) f2 p'
  | fan1, cons pr77 h p' => cons7 h (sr pr59) pr59 p'
  | fan1, cons8 h f1 f2 f3 p' => cons8 h (sr f1) f2 f3 p'
  | fan1, cons pr88 h p' => cons8 h (sr pr59) pr59 pr59 p'
  | fan2, cons7 h f1 f2 p' => cons7 h f1 (sr f2) p'
  | fan2, cons pr77 h p' => cons7 h pr59 (sr pr59) p'
  | fan2, cons8 h f1 f2 f3 p' => cons8 h f1 (sr f2) f3 p'
  | fan2, cons pr88 h p' => cons8 h pr59 (sr pr59) pr59 p'
  | fan3, cons8 h f1 f2 f3 p' => cons8 h f1 f2 (sr f3) p'
  | fan3, cons pr88 h p' => cons8 h pr59 pr59 (sr pr59) p'
  | _, q => q

/-- **Part split** (Gonthier's `split_part`): `p` with the range `r` at location `i` of subpart
`j` replaced by `splitRange k lo r`, that is `cat (take j p) (splitSub i k lo (drop j p))`; a
fan location of a `cons` subpart with a fixed spoke arity is first expanded into the
corresponding fan form. -/
def splitPart (i : SubpartLoc) (j k : ℕ) (lo : Bool) (p : Part) : Part :=
  cat (take j p) (splitSub i k lo (drop j p))

/-- **Part comparison** (Gonthier's `cmp_part`): the set comparison of `p` and the sector `q`,
viewed as sets of pointed maps, combining the range comparisons subpart by subpart with
`meetPrel`; `q = nil` gives `subset`, and incompatible fixed spoke arities give `disjoint`. -/
def cmpPart : Part → Part → PartRel
  | cons sp hp p', cons sq hq q' =>
    meetPrel (cmpRange sp sq) (meetPrel (cmpRange hp hq) (cmpPart p' q'))
  | cons6 hp _ p', cons sq hq q' =>
    meetPrel (cmpRange pr66 sq) (meetPrel (cmpRange hp hq) (cmpPart p' q'))
  | cons7 hp _ _ p', cons sq hq q' =>
    meetPrel (cmpRange pr77 sq) (meetPrel (cmpRange hp hq) (cmpPart p' q'))
  | cons8 hp _ _ _ p', cons sq hq q' =>
    meetPrel (cmpRange pr88 sq) (meetPrel (cmpRange hp hq) (cmpPart p' q'))
  | cons sp hp p', cons6 hq _ q' =>
    meetPrel (notPsubset (cmpRange sp pr66)) (meetPrel (cmpRange hp hq) (cmpPart p' q'))
  | cons sp hp p', cons7 hq _ _ q' =>
    meetPrel (notPsubset (cmpRange sp pr77)) (meetPrel (cmpRange hp hq) (cmpPart p' q'))
  | cons sp hp p', cons8 hq _ _ _ q' =>
    meetPrel (notPsubset (cmpRange sp pr88)) (meetPrel (cmpRange hp hq) (cmpPart p' q'))
  | cons6 hp f1p p', cons6 hq f1q q' =>
    meetPrel (cmpRange hp hq) (meetPrel (cmpRange f1p f1q) (cmpPart p' q'))
  | cons7 hp f1p f2p p', cons7 hq f1q f2q q' =>
    meetPrel (cmpRange hp hq) (meetPrel (cmpRange f1p f1q)
      (meetPrel (cmpRange f2p f2q) (cmpPart p' q')))
  | cons8 hp f1p f2p f3p p', cons8 hq f1q f2q f3q q' =>
    meetPrel (cmpRange hp hq) (meetPrel (cmpRange f1p f1q)
      (meetPrel (cmpRange f2p f2q) (meetPrel (cmpRange f3p f3q) (cmpPart p' q'))))
  | _, nil => .subset
  | nil, _ => .straddle
  | _, _ => .disjoint

/-- **Part intersection** (Gonthier's `meet_part`): `p` with each range intersected with the
corresponding range of the sector `q` (fans of `q` are added to `p`), truncated to `p`. -/
def meetPart : Part → Part → Part
  | cons sp hp p', cons sq hq q' => cons (meetRange sp sq) (meetRange hp hq) (meetPart p' q')
  | cons6 hp f1 p', cons _ hq q' => cons6 (meetRange hp hq) f1 (meetPart p' q')
  | cons7 hp f1 f2 p', cons _ hq q' => cons7 (meetRange hp hq) f1 f2 (meetPart p' q')
  | cons8 hp f1 f2 f3 p', cons _ hq q' => cons8 (meetRange hp hq) f1 f2 f3 (meetPart p' q')
  | cons _ hp p', cons6 hq f1 q' => cons6 (meetRange hp hq) f1 (meetPart p' q')
  | cons _ hp p', cons7 hq f1 f2 q' => cons7 (meetRange hp hq) f1 f2 (meetPart p' q')
  | cons _ hp p', cons8 hq f1 f2 f3 q' => cons8 (meetRange hp hq) f1 f2 f3 (meetPart p' q')
  | cons6 hp f1p p', cons6 hq f1q q' =>
    cons6 (meetRange hp hq) (meetRange f1p f1q) (meetPart p' q')
  | cons7 hp f1p f2p p', cons7 hq f1q f2q q' =>
    cons7 (meetRange hp hq) (meetRange f1p f1q) (meetRange f2p f2q) (meetPart p' q')
  | cons8 hp f1p f2p f3p p', cons8 hq f1q f2q f3q q' =>
    cons8 (meetRange hp hq) (meetRange f1p f1q) (meetRange f2p f2q) (meetRange f3p f3q)
      (meetPart p' q')
  | p, _ => p

/-! ### Range lemmas -/

/-- `RelHolds c b` reads the comparison outcome `c` as a statement about the second set: `b` if
`c = subset`, `¬ b` if `c = disjoint`, and nothing if `c = straddle`. -/
def RelHolds : PartRel → Prop → Prop
  | .subset, b => b
  | .disjoint, b => ¬ b
  | .straddle, _ => True

instance (c : PartRel) (b : Prop) [Decidable b] : Decidable (RelHolds c b) := by
  cases c <;> simp only [RelHolds] <;> infer_instance

lemma relHolds_meetPrel {c c' : PartRel} {A B : Prop} (h : RelHolds c A) (h' : RelHolds c' B) :
    RelHolds (meetPrel c c') (A ∧ B) := by
  cases c <;> cases c' <;> simp_all [RelHolds, meetPrel, notPsubset]

lemma relHolds_notPsubset {c : PartRel} {A : Prop} (h : RelHolds c A) :
    RelHolds (notPsubset c) A := by
  cases c <;> simp_all [RelHolds, notPsubset]

lemma relHolds_weaken {c : PartRel} {A B : Prop} (h : RelHolds c A) (hc : c ≠ .subset)
    (hBA : B → A) : RelHolds c B := by
  cases c with
  | disjoint => exact fun hb => h (hBA hb)
  | straddle => trivial
  | subset => exact absurd rfl hc

lemma relHolds_of_iff {c : PartRel} {A B : Prop} (h : RelHolds c A) (hAB : A ↔ B) :
    RelHolds c B := by
  rwa [← hAB]

lemma meetPrel_ne_subset {c c' : PartRel} (hc : c ≠ .subset) : meetPrel c c' ≠ .subset := by
  cases c <;> cases c' <;> simp_all [meetPrel, notPsubset]

lemma notPsubset_ne_subset (c : PartRel) : notPsubset c ≠ .subset := by
  cases c <;> simp [notPsubset]

lemma Prange.mem_iff (r : Prange) (n : ℕ) :
    r.mem n = true ↔ r.lo ≤ n ∧ (r.hi = 9 ∨ n ≤ r.hi) := by
  simp [Prange.mem]

lemma Prange.mem_min (r : Prange) (n : ℕ) : r.mem n = r.mem (min n 9) := by
  rcases le_total n 9 with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Bool.eq_iff_iff, Prange.mem_iff, Prange.mem_iff]
    cases r <;> simp [Prange.lo, Prange.hi] <;> omega

private lemma mem_cmp_range_fin :
    ∀ (r1 r2 : Prange) (k : Fin 10), r1.mem k = true →
      RelHolds (cmpRange r1 r2) (r2.mem k = true) := by
  intro r1 r2; cases r1 <;> cases r2 <;> decide

lemma mem_cmpRange {r1 : Prange} {n : ℕ} (h : r1.mem n = true) (r2 : Prange) :
    RelHolds (cmpRange r1 r2) (r2.mem n = true) := by
  rw [Prange.mem_min] at h ⊢
  exact mem_cmp_range_fin r1 r2 ⟨min n 9, by omega⟩ h

private lemma mem_meet_range_fin :
    ∀ (r1 r2 : Prange) (k : Fin 10), r1.mem k = true → r2.mem k = true →
      (meetRange r1 r2).mem k = true := by
  intro r1 r2; cases r1 <;> cases r2 <;> decide

lemma mem_meetRange {r1 r2 : Prange} {n : ℕ} (h1 : r1.mem n = true) (h2 : r2.mem n = true) :
    (meetRange r1 r2).mem n = true := by
  rw [Prange.mem_min] at h1 h2 ⊢
  exact mem_meet_range_fin r1 r2 ⟨min n 9, by omega⟩ h1 h2


private lemma mem_splitRange_fin (k : ℕ) (hk : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) :
    ∀ (r : Prange) (lo : Bool) (b : Fin 10), goodRsplit k r = true →
      (splitRange k lo r).mem b = ((lo ^^ decide (k < b)) && r.mem b) := by
  rcases hk with rfl | rfl | rfl | rfl <;> intro r lo <;> cases r <;> cases lo <;> decide

lemma goodRsplit_range {k : ℕ} {r : Prange} (h : goodRsplit k r = true) :
    k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
  by_contra hk
  have : prangeLo k = pr59 := by
    unfold prangeLo; split <;> simp_all
  rw [goodRsplit, this] at h
  cases r <;> simp [cmpRange, Prange.lo, Prange.hi] at h

/-- **Split range membership** (Gonthier's `fit_split_range`): for a splittable range,
`a ∈ splitRange k lo r` if and only if `lo xor (k < a)` and `a ∈ r`. -/
lemma mem_splitRange {k : ℕ} {r : Prange} (h : goodRsplit k r = true) (lo : Bool) (a : ℕ) :
    (splitRange k lo r).mem a = ((lo ^^ decide (k < a)) && r.mem a) := by
  have hk := goodRsplit_range h
  have hka : decide (k < a) = decide (k < min a 9) := by
    rcases le_total a 9 with ha | ha
    · rw [min_eq_left ha]
    · rw [min_eq_right ha]; simp only [decide_eq_decide]; omega
  rw [Prange.mem_min, hka, Prange.mem_min r a]
  exact mem_splitRange_fin k hk r lo ⟨min a 9, by omega⟩ h

/-! ### List-like properties of parts -/

namespace Part

@[simp] lemma size_cat (p q : Part) : (cat p q).size = p.size + q.size := by
  induction p <;> simp_all [cat, size] <;> omega

@[simp] lemma size_drop (n : ℕ) (p : Part) : (drop n p).size = p.size - n := by
  induction n generalizing p with
  | zero => cases p <;> simp [drop]
  | succ n ih => cases p <;> simp_all [drop, size]

lemma cat_take_drop (n : ℕ) (p : Part) : cat (take n p) (drop n p) = p := by
  induction n generalizing p with
  | zero => cases p <;> simp [take, drop, cat]
  | succ n ih => cases p <;> simp_all [take, drop, cat]

lemma drop_of_size_le {n : ℕ} {p : Part} (h : p.size ≤ n) : drop n p = nil := by
  induction n generalizing p with
  | zero => cases p <;> simp_all [size, drop]
  | succ n ih => cases p <;> simp_all [size, drop]

lemma take_of_size_le {n : ℕ} {p : Part} (h : p.size ≤ n) : take n p = p := by
  induction n generalizing p with
  | zero => cases p <;> simp_all [size, take]
  | succ n ih => cases p <;> simp_all [size, take]

lemma rot_of_size_le {n : ℕ} {p : Part} (h : p.size ≤ n) : rot n p = p := by
  rw [rot, drop_of_size_le h, take_of_size_le h, cat]

@[simp] lemma size_rot (n : ℕ) (p : Part) : (rot n p).size = p.size := by
  have h := congrArg size (cat_take_drop n p)
  simp only [size_cat] at h
  simp only [rot, size_cat]
  omega

lemma catrev_eq (p q : Part) : catrev p q = cat (rev p) q := by
  suffices ∀ p r q, catrev p (cat r q) = cat (catrev p r) q by
    simpa [rev, cat] using this p nil q
  intro p
  induction p with
  | nil => intro r q; rfl
  | cons s h p ih => intro r q; exact ih (cons s h r) q
  | cons6 h f1 p ih => intro r q; exact ih (cons6 h f1 r) q
  | cons7 h f1 f2 p ih => intro r q; exact ih (cons7 h f1 f2 r) q
  | cons8 h f1 f2 f3 p ih => intro r q; exact ih (cons8 h f1 f2 f3 r) q

@[simp] lemma size_catrev (p q : Part) : (catrev p q).size = p.size + q.size := by
  induction p generalizing q <;> simp_all [catrev, size] <;> omega

@[simp] lemma size_rev (p : Part) : (rev p).size = p.size := by simp [rev, size]

lemma rev_rev (p : Part) : rev (rev p) = p := by
  suffices ∀ p q, catrev (catrev p q) nil = catrev q p by simpa [rev, catrev] using this p nil
  intro p
  induction p with
  | nil => intro q; rfl
  | cons s h p ih => intro q; exact ih (cons s h q)
  | cons6 h f1 p ih => intro q; exact ih (cons6 h f1 q)
  | cons7 h f1 f2 p ih => intro q; exact ih (cons7 h f1 f2 q)
  | cons8 h f1 f2 f3 p ih => intro q; exact ih (cons8 h f1 f2 f3 q)

@[simp] lemma size_meetPart (p q : Part) : (meetPart p q).size = p.size := by
  induction p generalizing q <;> cases q <;> simp_all [meetPart, size]

@[simp] lemma size_pcons_ (n : ℕ) : (pcons_ n).size = n := by
  induction n <;> simp_all [pcons_, size]

lemma size_splitSub (i : SubpartLoc) (k : ℕ) (lo : Bool) (q : Part) :
    (splitSub i k lo q).size = q.size := by
  unfold splitSub
  split <;> simp [size]

lemma size_splitPart (i : SubpartLoc) (j k : ℕ) (lo : Bool) (p : Part) :
    (splitPart i j k lo p).size = p.size := by
  have h := congrArg size (cat_take_drop j p)
  simp only [size_cat] at h
  simp only [splitPart, size_cat, size_splitSub]
  exact h

lemma size_mirrorRec (h0 : Prange) (rp p : Part) :
    (mirrorRec h0 rp p).size = p.size + rp.size := by
  induction p generalizing rp with
  | nil => simp [mirrorRec, size]
  | cons s h p ih => simp only [mirrorRec, ih, size]; omega
  | cons6 h f1 p ih => simp only [mirrorRec, ih, size]; omega
  | cons7 h f1 f2 p ih => simp only [mirrorRec, ih, size]; omega
  | cons8 h f1 f2 f3 p ih => simp only [mirrorRec, ih, size]; omega

/-- Gonthier's `size_mirror_part`. -/
@[simp] lemma size_mirror (p : Part) : (mirror p).size = p.size := by
  simp [mirror, size_mirrorRec, size]

lemma nextHat_getHat (p : Part) : nextHat (getHat p) p = getHat p := by
  cases p <;> rfl

private lemma mirror_mirrorRec (h0 : Prange) (p q : Part)
    (hq : nextHat (if p = nil then pr59 else h0) q = nextHat h0 p) :
    mirror (mirrorRec h0 q p) = mirrorRec h0 p q := by
  induction p generalizing q with
  | nil =>
    simp only [ite_true] at hq
    exact congrArg (fun h => mirrorRec h nil q) hq
  | cons s h p ih =>
    rw [mirrorRec, ih _ rfl, mirrorRec]
    simp only [reduceCtorEq, ite_false] at hq
    rw [hq]; rfl
  | cons6 h f1 p ih =>
    rw [mirrorRec, ih _ rfl, mirrorRec]
    simp only [reduceCtorEq, ite_false] at hq
    rw [hq]; rfl
  | cons7 h f1 f2 p ih =>
    rw [mirrorRec, ih _ rfl, mirrorRec]
    simp only [reduceCtorEq, ite_false] at hq
    rw [hq]; rfl
  | cons8 h f1 f2 f3 p ih =>
    rw [mirrorRec, ih _ rfl, mirrorRec]
    simp only [reduceCtorEq, ite_false] at hq
    rw [hq]; rfl

/-- Gonthier's `mirror_mirror_part`: mirroring is an involution. -/
lemma mirror_mirror (p : Part) : mirror (mirror p) = p := by
  have := mirror_mirrorRec (getHat p) p nil (by cases p <;> rfl)
  change mirror (mirrorRec (getHat p) nil p) = p
  rw [this]
  rfl

end Part

/-! ### Matching semantics -/

namespace Hypermap

variable (G : Hypermap)

/-- **Subpart locations as darts** (Gonthier's `subpart_loc_move`): for a hub dart `x`, the spoke
dart is `edge x`, the hat dart is `edge (face² (edge x))`, and the fan darts are
`edge (face³ (edge x))`, `edge (face⁴ (edge x))` and `edge (face⁵ (edge x))`. -/
def locDart : SubpartLoc → G.Dart → G.Dart
  | .spoke, x => G.edge x
  | .hat, x => G.edge (G.face^[2] (G.edge x))
  | .fan1, x => G.edge (G.face^[3] (G.edge x))
  | .fan2, x => G.edge (G.face^[4] (G.edge x))
  | .fan3, x => G.edge (G.face^[5] (G.edge x))

/-- **Fitting a part sector** (Gonthier's `fitp`): the darts `x, face x, face² x, …` match the
successive subparts of `p`: for each subpart, the arities of its spoke, hat and known fans
(`locDart`) lie in its ranges, and a fan form fixes the spoke arity to `6`, `7` or `8`. -/
def fitp : G.Dart → Part → Prop
  | _, .nil => True
  | x, .cons s h p =>
    s.mem (G.arity (G.locDart .spoke x)) ∧ h.mem (G.arity (G.locDart .hat x)) ∧ fitp (G.face x) p
  | x, .cons6 h f1 p =>
    pr66.mem (G.arity (G.locDart .spoke x)) ∧ h.mem (G.arity (G.locDart .hat x)) ∧
      f1.mem (G.arity (G.locDart .fan1 x)) ∧ fitp (G.face x) p
  | x, .cons7 h f1 f2 p =>
    pr77.mem (G.arity (G.locDart .spoke x)) ∧ h.mem (G.arity (G.locDart .hat x)) ∧
      f1.mem (G.arity (G.locDart .fan1 x)) ∧ f2.mem (G.arity (G.locDart .fan2 x)) ∧
      fitp (G.face x) p
  | x, .cons8 h f1 f2 f3 p =>
    pr88.mem (G.arity (G.locDart .spoke x)) ∧ h.mem (G.arity (G.locDart .hat x)) ∧
      f1.mem (G.arity (G.locDart .fan1 x)) ∧ f2.mem (G.arity (G.locDart .fan2 x)) ∧
      f3.mem (G.arity (G.locDart .fan3 x)) ∧ fitp (G.face x) p

/-- **Exact fit** (Gonthier's `exact_fitp`): `x` fits `p` and the hub arity is the size of `p`:
`arity x = p.size ∧ fitp x p`. -/
def ExactFitp (x : G.Dart) (p : Part) : Prop := G.arity x = p.size ∧ G.fitp x p

/-- **Tight fit** (Gonthier's `tight_fitp`): for `(u, p)`, the hub arity lies in `u` and `x` fits
the sector `p`. -/
def TightFitp (x : G.Dart) (up : Prange × Part) : Prop :=
  up.1.mem (G.arity x) = true ∧ G.fitp x up.2

variable {G}

lemma fitp_drop (n : ℕ) {p : Part} {x : G.Dart} (h : G.fitp x p) :
    G.fitp (G.face^[n] x) (Part.drop n p) := by
  induction n generalizing p x with
  | zero => cases p <;> simpa [Part.drop] using h
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases p with
    | nil => simp [Part.drop, fitp]
    | cons s h' p => exact ih h.2.2
    | cons6 h' f1 p => exact ih h.2.2.2
    | cons7 h' f1 f2 p => exact ih h.2.2.2.2
    | cons8 h' f1 f2 f3 p => exact ih h.2.2.2.2.2

lemma fitp_cat (x : G.Dart) (p q : Part) :
    G.fitp x (Part.cat p q) ↔ G.fitp x p ∧ G.fitp (G.face^[p.size] x) q := by
  induction p generalizing x with
  | nil => simp [Part.cat, fitp, Part.size]
  | cons s h p ih =>
    simp only [Part.cat, fitp, ih, Part.size, Function.iterate_succ_apply]; tauto
  | cons6 h f1 p ih =>
    simp only [Part.cat, fitp, ih, Part.size, Function.iterate_succ_apply]; tauto
  | cons7 h f1 f2 p ih =>
    simp only [Part.cat, fitp, ih, Part.size, Function.iterate_succ_apply]; tauto
  | cons8 h f1 f2 f3 p ih =>
    simp only [Part.cat, fitp, ih, Part.size, Function.iterate_succ_apply]; tauto

lemma iterate_face_mod (x : G.Dart) (n : ℕ) :
    G.face^[n] x = G.face^[n % G.arity x] x :=
  (Function.iterate_mod_minimalPeriod_eq).symm

lemma exactFitp_rot {n : ℕ} {p : Part} (hn : n ≤ p.size) (x : G.Dart) :
    G.ExactFitp x p ↔ G.ExactFitp (G.face^[n] x) (Part.rot n p) := by
  unfold ExactFitp
  rw [arity_face_iterate, Part.size_rot]
  constructor
  · rintro ⟨hx, hp⟩
    refine ⟨hx, ?_⟩
    rw [← Part.cat_take_drop n p, fitp_cat] at hp
    have hsz : (Part.take n p).size = n := by
      have h := congrArg Part.size (Part.cat_take_drop n p)
      simp only [Part.size_cat, Part.size_drop] at h
      omega
    rw [hsz] at hp
    rw [Part.rot, fitp_cat, Part.size_drop, ← Function.iterate_add_apply]
    refine ⟨hp.2, ?_⟩
    rw [show p.size - n + n = G.arity x by omega, face_iterate_arity]
    exact hp.1
  · rintro ⟨hx, hp⟩
    refine ⟨hx, ?_⟩
    rw [Part.rot, fitp_cat, Part.size_drop, ← Function.iterate_add_apply,
      show p.size - n + n = G.arity x by omega, face_iterate_arity] at hp
    have hsz : (Part.take n p).size = n := by
      have h := congrArg Part.size (Part.cat_take_drop n p)
      simp only [Part.size_cat, Part.size_drop] at h
      omega
    rw [← Part.cat_take_drop n p, fitp_cat, hsz]
    exact ⟨hp.2, hp.1⟩

lemma fitp_catrev (x : G.Dart) (p q : Part) :
    G.fitp x (Part.catrev p q) ↔ G.fitp x (Part.rev p) ∧ G.fitp (G.face^[p.size] x) q := by
  rw [Part.catrev_eq, fitp_cat, Part.size_rev]

/-- **Comparison soundness** (Gonthier's `fitp_cmp`): if `x` fits `p`, then `cmpPart p q`
correctly predicts whether `x` fits `q`. -/
lemma fitp_cmp {p : Part} {x : G.Dart} (hp : G.fitp x p) (q : Part) :
    RelHolds (cmpPart p q) (G.fitp x q) := by
  induction p generalizing x q with
  | nil =>
    cases q <;> simp [cmpPart, RelHolds, fitp]
  | cons sp hp' p ih =>
    obtain ⟨hs, hh, hrest⟩ := hp
    cases q with
    | nil => simp [cmpPart, RelHolds, fitp]
    | cons sq hq q =>
      simpa [cmpPart, fitp] using
        relHolds_meetPrel (mem_cmpRange hs sq) (relHolds_meetPrel (mem_cmpRange hh hq) (ih hrest q))
    | cons6 hq f1 q =>
      refine relHolds_weaken (relHolds_meetPrel (relHolds_notPsubset (mem_cmpRange hs pr66))
        (relHolds_meetPrel (mem_cmpRange hh hq) (ih hrest q)))
        (meetPrel_ne_subset (notPsubset_ne_subset _)) ?_
      simp only [fitp]; tauto
    | cons7 hq f1 f2 q =>
      refine relHolds_weaken (relHolds_meetPrel (relHolds_notPsubset (mem_cmpRange hs pr77))
        (relHolds_meetPrel (mem_cmpRange hh hq) (ih hrest q)))
        (meetPrel_ne_subset (notPsubset_ne_subset _)) ?_
      simp only [fitp]; tauto
    | cons8 hq f1 f2 f3 q =>
      refine relHolds_weaken (relHolds_meetPrel (relHolds_notPsubset (mem_cmpRange hs pr88))
        (relHolds_meetPrel (mem_cmpRange hh hq) (ih hrest q)))
        (meetPrel_ne_subset (notPsubset_ne_subset _)) ?_
      simp only [fitp]; tauto
  | cons6 hp' f1p p ih =>
    obtain ⟨hs, hh, hf1, hrest⟩ := hp
    cases q with
    | nil => simp [cmpPart, RelHolds, fitp]
    | cons sq hq q =>
      simpa [cmpPart, fitp] using
        relHolds_meetPrel (mem_cmpRange hs sq) (relHolds_meetPrel (mem_cmpRange hh hq) (ih hrest q))
    | cons6 hq f1q q =>
      have := relHolds_meetPrel (mem_cmpRange hh hq)
        (relHolds_meetPrel (mem_cmpRange hf1 f1q) (ih hrest q))
      simp only [cmpPart, fitp]
      exact relHolds_of_iff this (by simp [hs])
    | cons7 hq f1 f2 q =>
      simp only [cmpPart, RelHolds, fitp]
      rintro ⟨h7, -⟩
      revert hs h7
      generalize G.arity (G.locDart .spoke x) = a
      intro hs h7; rw [Prange.mem_iff] at hs h7; simp [Prange.lo, Prange.hi] at hs h7; omega
    | cons8 hq f1 f2 f3 q =>
      simp only [cmpPart, RelHolds, fitp]
      rintro ⟨h8, -⟩
      revert hs h8
      generalize G.arity (G.locDart .spoke x) = a
      intro hs h8; rw [Prange.mem_iff] at hs h8; simp [Prange.lo, Prange.hi] at hs h8; omega
  | cons7 hp' f1p f2p p ih =>
    obtain ⟨hs, hh, hf1, hf2, hrest⟩ := hp
    cases q with
    | nil => simp [cmpPart, RelHolds, fitp]
    | cons sq hq q =>
      simpa [cmpPart, fitp] using
        relHolds_meetPrel (mem_cmpRange hs sq) (relHolds_meetPrel (mem_cmpRange hh hq) (ih hrest q))
    | cons6 hq f1 q =>
      simp only [cmpPart, RelHolds, fitp]
      rintro ⟨h6, -⟩
      revert hs h6
      generalize G.arity (G.locDart .spoke x) = a
      intro hs h6; rw [Prange.mem_iff] at hs h6; simp [Prange.lo, Prange.hi] at hs h6; omega
    | cons7 hq f1q f2q q =>
      have := relHolds_meetPrel (mem_cmpRange hh hq) (relHolds_meetPrel (mem_cmpRange hf1 f1q)
        (relHolds_meetPrel (mem_cmpRange hf2 f2q) (ih hrest q)))
      simp only [cmpPart, fitp]
      exact relHolds_of_iff this (by simp [hs])
    | cons8 hq f1 f2 f3 q =>
      simp only [cmpPart, RelHolds, fitp]
      rintro ⟨h8, -⟩
      revert hs h8
      generalize G.arity (G.locDart .spoke x) = a
      intro hs h8; rw [Prange.mem_iff] at hs h8; simp [Prange.lo, Prange.hi] at hs h8; omega
  | cons8 hp' f1p f2p f3p p ih =>
    obtain ⟨hs, hh, hf1, hf2, hf3, hrest⟩ := hp
    cases q with
    | nil => simp [cmpPart, RelHolds, fitp]
    | cons sq hq q =>
      simpa [cmpPart, fitp] using
        relHolds_meetPrel (mem_cmpRange hs sq) (relHolds_meetPrel (mem_cmpRange hh hq) (ih hrest q))
    | cons6 hq f1 q =>
      simp only [cmpPart, RelHolds, fitp]
      rintro ⟨h6, -⟩
      revert hs h6
      generalize G.arity (G.locDart .spoke x) = a
      intro hs h6; rw [Prange.mem_iff] at hs h6; simp [Prange.lo, Prange.hi] at hs h6; omega
    | cons7 hq f1 f2 q =>
      simp only [cmpPart, RelHolds, fitp]
      rintro ⟨h7, -⟩
      revert hs h7
      generalize G.arity (G.locDart .spoke x) = a
      intro hs h7; rw [Prange.mem_iff] at hs h7; simp [Prange.lo, Prange.hi] at hs h7; omega
    | cons8 hq f1q f2q f3q q =>
      have := relHolds_meetPrel (mem_cmpRange hh hq) (relHolds_meetPrel (mem_cmpRange hf1 f1q)
        (relHolds_meetPrel (mem_cmpRange hf2 f2q)
          (relHolds_meetPrel (mem_cmpRange hf3 f3q) (ih hrest q))))
      simp only [cmpPart, fitp]
      exact relHolds_of_iff this (by simp [hs])


/-- **Intersection soundness** (Gonthier's `fitp_meet`): a dart fitting `p` and `q` fits
`meetPart p q`. -/
lemma fitp_meet {p q : Part} {x : G.Dart} (hp : G.fitp x p) (hq : G.fitp x q) :
    G.fitp x (meetPart p q) := by
  induction p generalizing q x with
  | nil => cases q <;> simp [meetPart, fitp]
  | cons sp hp' p ih =>
    obtain ⟨hs, hh, hr⟩ := hp
    cases q with
    | nil => exact ⟨hs, hh, hr⟩
    | cons sq hq' q =>
      obtain ⟨hs', hh', hr'⟩ := hq
      exact ⟨mem_meetRange hs hs', mem_meetRange hh hh', ih hr hr'⟩
    | cons6 hq' f1 q =>
      obtain ⟨hs', hh', hf, hr'⟩ := hq
      exact ⟨hs', mem_meetRange hh hh', hf, ih hr hr'⟩
    | cons7 hq' f1 f2 q =>
      obtain ⟨hs', hh', hf1, hf2, hr'⟩ := hq
      exact ⟨hs', mem_meetRange hh hh', hf1, hf2, ih hr hr'⟩
    | cons8 hq' f1 f2 f3 q =>
      obtain ⟨hs', hh', hf1, hf2, hf3, hr'⟩ := hq
      exact ⟨hs', mem_meetRange hh hh', hf1, hf2, hf3, ih hr hr'⟩
  | cons6 hp' f1p p ih =>
    obtain ⟨hs, hh, hf, hr⟩ := hp
    cases q with
    | nil => exact ⟨hs, hh, hf, hr⟩
    | cons sq hq' q =>
      obtain ⟨-, hh', hr'⟩ := hq
      exact ⟨hs, mem_meetRange hh hh', hf, ih hr hr'⟩
    | cons6 hq' f1q q =>
      obtain ⟨-, hh', hf', hr'⟩ := hq
      exact ⟨hs, mem_meetRange hh hh', mem_meetRange hf hf', ih hr hr'⟩
    | cons7 => simp only [meetPart]; exact ⟨hs, hh, hf, hr⟩
    | cons8 => simp only [meetPart]; exact ⟨hs, hh, hf, hr⟩
  | cons7 hp' f1p f2p p ih =>
    obtain ⟨hs, hh, hf1, hf2, hr⟩ := hp
    cases q with
    | nil => exact ⟨hs, hh, hf1, hf2, hr⟩
    | cons sq hq' q =>
      obtain ⟨-, hh', hr'⟩ := hq
      exact ⟨hs, mem_meetRange hh hh', hf1, hf2, ih hr hr'⟩
    | cons7 hq' f1q f2q q =>
      obtain ⟨-, hh', hf1', hf2', hr'⟩ := hq
      exact ⟨hs, mem_meetRange hh hh', mem_meetRange hf1 hf1', mem_meetRange hf2 hf2', ih hr hr'⟩
    | cons6 => simp only [meetPart]; exact ⟨hs, hh, hf1, hf2, hr⟩
    | cons8 => simp only [meetPart]; exact ⟨hs, hh, hf1, hf2, hr⟩
  | cons8 hp' f1p f2p f3p p ih =>
    obtain ⟨hs, hh, hf1, hf2, hf3, hr⟩ := hp
    cases q with
    | nil => exact ⟨hs, hh, hf1, hf2, hf3, hr⟩
    | cons sq hq' q =>
      obtain ⟨-, hh', hr'⟩ := hq
      exact ⟨hs, mem_meetRange hh hh', hf1, hf2, hf3, ih hr hr'⟩
    | cons8 hq' f1q f2q f3q q =>
      obtain ⟨-, hh', hf1', hf2', hf3', hr'⟩ := hq
      exact ⟨hs, mem_meetRange hh hh', mem_meetRange hf1 hf1', mem_meetRange hf2 hf2',
        mem_meetRange hf3 hf3', ih hr hr'⟩
    | cons6 => simp only [meetPart]; exact ⟨hs, hh, hf1, hf2, hf3, hr⟩
    | cons7 => simp only [meetPart]; exact ⟨hs, hh, hf1, hf2, hf3, hr⟩

lemma exactFitp_meet {p q : Part} {x : G.Dart} (hp : G.ExactFitp x p) (hq : G.fitp x q) :
    G.ExactFitp x (meetPart p q) :=
  ⟨by rw [Part.size_meetPart]; exact hp.1, fitp_meet hp.2 hq⟩

lemma fitp_pcons_ (hG : G.Pentagonal) (x : G.Dart) (n : ℕ) : G.fitp x (Part.pcons_ n) := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_, ?_, ih _⟩ <;> rw [Prange.mem_iff] <;>
      simp only [Prange.lo, Prange.hi, true_or, and_true] <;> exact hG _

lemma exactFitp_pcons_ (hG : G.Pentagonal) (x : G.Dart) :
    G.ExactFitp x (Part.pcons_ (G.arity x)) :=
  ⟨(Part.size_pcons_ _).symm, fitp_pcons_ hG x _⟩

lemma mem_pr59 (hG : G.Pentagonal) (z : G.Dart) : pr59.mem (G.arity z) = true := by
  rw [Prange.mem_iff]; simp only [Prange.lo, Prange.hi, true_or, and_true]; exact hG z

lemma fitp_splitSub (hG : G.Pentagonal) {i : SubpartLoc} {k : ℕ} {q : Part}
    (h : goodSplitSub i k q = true) (lo : Bool) (y : G.Dart) :
    G.fitp y (splitSub i k lo q) ↔
      (lo ^^ decide (k < G.arity (G.locDart i y))) = true ∧ G.fitp y q := by
  have h59 := mem_pr59 hG
  rcases q with _ | ⟨s, h1, p'⟩ | ⟨h1, f1, p'⟩ | ⟨h1, f1, f2, p'⟩ | ⟨h1, f1, f2, f3, p'⟩ <;>
    cases i
  all_goals (try cases s)
  all_goals simp only [goodSplitSub, Bool.false_eq_true] at h
  all_goals simp only [splitSub, fitp, mem_splitRange h, h59, Bool.and_eq_true, and_true]
  all_goals tauto

lemma take_size_of_goodSplit {i : SubpartLoc} {j k : ℕ} {p : Part}
    (h : goodSplit i j k p = true) : (Part.take j p).size = j := by
  have hsz := congrArg Part.size (Part.cat_take_drop j p)
  simp only [Part.size_cat, Part.size_drop] at hsz
  have hj : j < p.size := by
    by_contra hj
    have h0 : (Part.drop j p).size = 0 := by rw [Part.size_drop]; omega
    have : Part.drop j p = .nil := by
      cases hd : Part.drop j p <;> simp_all [Part.size]
    simp [goodSplit, this, goodSplitSub] at h
  omega

/-- **Split soundness** (Gonthier's `fitp_split`): in a pentagonal map, for a good split, `x`
fits the refined part exactly if and only if it fits `p` exactly and the arity at location `i`
of subpart `j` is on the `lo` side of `k`. -/
lemma exactFitp_splitPart (hG : G.Pentagonal) {i : SubpartLoc} {j k : ℕ} {p : Part}
    (h : goodSplit i j k p = true) (lo : Bool) (x : G.Dart) :
    G.ExactFitp x (splitPart i j k lo p) ↔
      (lo ^^ decide (k < G.arity (G.locDart i (G.face^[j] x)))) = true ∧ G.ExactFitp x p := by
  have hj := take_size_of_goodSplit h
  unfold ExactFitp
  rw [Part.size_splitPart, splitPart, fitp_cat, hj, fitp_splitSub hG h]
  conv_rhs => rw [← Part.cat_take_drop j p, fitp_cat, hj]
  rw [Part.cat_take_drop]
  tauto

/-! ### Mirror images -/

private lemma mirror_face_apply (u : G.Dart) : G.mirror.face u = G.edge (G.node u) :=
  G.facePerm_symm_apply u

private lemma mirror_edge_apply (u : G.Dart) : G.mirror.edge u = G.face (G.node u) := rfl

private lemma face_mirror_face (u : G.Dart) : G.face (G.mirror.face u) = u :=
  G.facePerm.apply_symm_apply u

private lemma face_facePerm_symm (u : G.Dart) : G.face (G.facePerm.symm u) = u :=
  G.facePerm.apply_symm_apply u

private lemma mirror_face_face (u : G.Dart) : G.mirror.face (G.face u) = u :=
  G.facePerm.symm_apply_apply u

private lemma face_iterate_mirror_face_iterate (k : ℕ) (u : G.Dart) :
    G.face^[k] (G.mirror.face^[k] u) = u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply (f := G.face),
      Function.iterate_succ_apply' (f := G.mirror.face), face_mirror_face, ih]

private lemma mirror_face_iterate {k : ℕ} {v : G.Dart} (hk : k ≤ G.arity v) :
    G.mirror.face^[k] v = G.face^[G.arity v - k] v := by
  apply (G.face_bijective.injective.iterate k)
  rw [face_iterate_mirror_face_iterate, ← Function.iterate_add_apply,
    show k + (G.arity v - k) = G.arity v by omega, face_iterate_arity]

private lemma face_eq_node_node_edge (hG : G.PlainCubic) (x : G.Dart) :
    G.face x = G.node (G.node (G.edge x)) := by
  rw [hG.cubic.node_node, hG.plain.edge_edge]

private lemma mirror_edge_eq (hG : G.PlainCubic) (u : G.Dart) :
    G.mirror.edge u = G.face (G.edge (G.mirror.face u)) := by
  rw [mirror_edge_apply, mirror_face_apply, hG.plain.edge_edge]

private lemma mirror_arity_loc (hG : G.PlainCubic) (u : G.Dart) (k : ℕ) :
    G.mirror.arity (G.mirror.edge (G.mirror.face^[k] (G.mirror.edge u))) =
      G.arity (G.edge (G.mirror.face^[k] (G.edge (G.mirror.face u)))) := by
  have hc : G.mirror.face (G.mirror.face^[k] (G.mirror.edge u)) =
      G.mirror.face^[k] (G.mirror.face (G.mirror.edge u)) :=
    (Function.iterate_succ_apply' _ _ _).symm.trans (Function.iterate_succ_apply _ _ _)
  rw [G.arity_mirror, mirror_edge_eq hG, G.arity_face, hc, mirror_edge_eq hG, mirror_face_face]

private lemma mirror_arity_spoke (hG : G.PlainCubic) (u : G.Dart) :
    G.mirror.arity (G.mirror.locDart .spoke u) = G.arity (G.locDart .spoke (G.mirror.face u)) := by
  change G.mirror.arity (G.mirror.edge u) = G.arity (G.edge (G.mirror.face u))
  rw [G.arity_mirror, mirror_edge_eq hG, G.arity_face]

private lemma edge_mirror_face_two (hG : G.PlainCubic) (w : G.Dart) :
    G.edge (G.mirror.face^[2] (G.edge w)) =
      G.face (G.edge (G.face^[2] (G.edge (G.face w)))) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, facePerm_symm_apply,
    face_eq_node_node_edge hG, hG.plain.edge_edge, hG.cubic.node_node_node]

private lemma mirror_arity_hat (hG : G.PlainCubic) (u : G.Dart) :
    G.mirror.arity (G.mirror.locDart .hat u) = G.arity (G.locDart .hat u) := by
  simp only [locDart]
  rw [mirror_arity_loc hG u 2, edge_mirror_face_two hG, G.arity_face, face_mirror_face]

private lemma mirror_arity_fan (hG : G.PlainCubic) (u : G.Dart) {k : ℕ}
    (hk : k ≤ G.arity (G.edge (G.mirror.face u))) :
    G.mirror.arity (G.mirror.edge (G.mirror.face^[k] (G.mirror.edge u))) =
      G.arity (G.edge (G.face^[G.arity (G.edge (G.mirror.face u)) - k]
        (G.edge (G.mirror.face u)))) := by
  rw [mirror_arity_loc hG u k, mirror_face_iterate hk]

@[simp] private lemma nextHat_cons (h0 s h : Prange) (p : Part) :
    nextHat h0 (.cons s h p) = h := rfl
@[simp] private lemma nextHat_cons6 (h0 h f1 : Prange) (p : Part) :
    nextHat h0 (.cons6 h f1 p) = h := rfl
@[simp] private lemma nextHat_cons7 (h0 h f1 f2 : Prange) (p : Part) :
    nextHat h0 (.cons7 h f1 f2 p) = h := rfl
@[simp] private lemma nextHat_cons8 (h0 h f1 f2 f3 : Prange) (p : Part) :
    nextHat h0 (.cons8 h f1 f2 f3 p) = h := rfl

private lemma mirror_arity_fan_eq (hG : G.PlainCubic) (u : G.Dart) {k j m : ℕ}
    (hm : G.arity (G.edge (G.mirror.face u)) = m) (hkm : k ≤ m) (hj : m - k = j) :
    G.mirror.arity (G.mirror.edge (G.mirror.face^[k] (G.mirror.edge u))) =
      G.arity (G.edge (G.face^[j] (G.edge (G.mirror.face u)))) := by
  rw [mirror_arity_fan hG u (by omega), hm, hj]

private lemma arity_eq_of_mem {r : Prange} {n m : ℕ} (hr : r.lo = m) (hr' : r.hi = m)
    (hm : m ≠ 9) (h : r.mem n = true) : n = m := by
  rw [Prange.mem_iff] at h
  omega

/-- The fit of a part `p` read backwards from `u` in `G`, as `mirrorRec h0` lays it out:
`mirrorFit G h0 u nil = True`, and for a first subpart `t` of `p` followed by `p'`,
`mirrorFit G h0 u p = fitp (face⁻¹ u) t' ∧ mirrorFit G h0 (face⁻¹ u) p'`, where `t'` is `t` with
its fans reversed and its hat replaced by `nextHat h0 p'`. -/
private def mirrorFit (G : Hypermap) (h0 : Prange) : G.Dart → Part → Prop
  | _, .nil => True
  | u, .cons s _ p =>
    G.fitp (G.mirror.face u) (.cons s (nextHat h0 p) .nil) ∧ mirrorFit G h0 (G.mirror.face u) p
  | u, .cons6 _ f1 p =>
    G.fitp (G.mirror.face u) (.cons6 (nextHat h0 p) f1 .nil) ∧ mirrorFit G h0 (G.mirror.face u) p
  | u, .cons7 _ f1 f2 p =>
    G.fitp (G.mirror.face u) (.cons7 (nextHat h0 p) f2 f1 .nil) ∧
      mirrorFit G h0 (G.mirror.face u) p
  | u, .cons8 _ f1 f2 f3 p =>
    G.fitp (G.mirror.face u) (.cons8 (nextHat h0 p) f3 f2 f1 .nil) ∧
      mirrorFit G h0 (G.mirror.face u) p

private lemma fitp_mirrorRec (h0 : Prange) (p rp : Part) (u : G.Dart) :
    G.fitp (G.mirror.face^[p.size] u) (mirrorRec h0 rp p) ↔
      mirrorFit G h0 u p ∧ G.fitp u rp := by
  induction p generalizing rp u with
  | nil => simp [mirrorRec, mirrorFit, Part.size]
  | cons s h p ih =>
    rw [mirrorRec, Part.size, Function.iterate_succ_apply, ih]
    simp only [mirrorFit, fitp, face_facePerm_symm, and_true]
    tauto
  | cons6 h f1 p ih =>
    rw [mirrorRec, Part.size, Function.iterate_succ_apply, ih]
    simp only [mirrorFit, fitp, face_facePerm_symm, and_true]
    tauto
  | cons7 h f1 f2 p ih =>
    rw [mirrorRec, Part.size, Function.iterate_succ_apply, ih]
    simp only [mirrorFit, fitp, face_facePerm_symm, and_true]
    tauto
  | cons8 h f1 f2 f3 p ih =>
    rw [mirrorRec, Part.size, Function.iterate_succ_apply, ih]
    simp only [mirrorFit, fitp, face_facePerm_symm, and_true]
    tauto

private lemma mirrorFit_iff (hG : G.PlainCubic) (h0 : Prange) (p : Part) (u : G.Dart) :
    mirrorFit G h0 u p ∧ (nextHat h0 p).mem (G.arity (G.locDart .hat u)) = true ↔
      G.mirror.fitp u p ∧
        h0.mem (G.arity (G.locDart .hat (G.mirror.face^[p.size] u))) = true := by
  induction p generalizing u with
  | nil => simp [mirrorFit, fitp, nextHat, Part.size]
  | cons s h p ih =>
    have := ih (G.mirror.face u)
    simp only [mirrorFit, fitp, nextHat_cons, Part.size, Function.iterate_succ_apply, and_true]
    rw [mirror_arity_spoke hG, mirror_arity_hat hG]
    tauto
  | cons6 h f1 p ih =>
    have := ih (G.mirror.face u)
    simp only [mirrorFit, fitp, nextHat_cons6, Part.size, Function.iterate_succ_apply, and_true]
    rw [mirror_arity_spoke hG, mirror_arity_hat hG]
    by_cases hs : pr66.mem (G.arity (G.locDart .spoke (G.mirror.face u))) = true
    · have e := arity_eq_of_mem (m := 6) rfl rfl (by norm_num) hs
      have hf1 : G.mirror.arity (G.mirror.locDart .fan1 u) =
          G.arity (G.locDart .fan1 (G.mirror.face u)) :=
        mirror_arity_fan_eq hG u e (by norm_num) rfl
      rw [hf1]
      tauto
    · exact iff_of_false (by tauto) (by tauto)
  | cons7 h f1 f2 p ih =>
    have := ih (G.mirror.face u)
    simp only [mirrorFit, fitp, nextHat_cons7, Part.size, Function.iterate_succ_apply, and_true]
    rw [mirror_arity_spoke hG, mirror_arity_hat hG]
    by_cases hs : pr77.mem (G.arity (G.locDart .spoke (G.mirror.face u))) = true
    · have e := arity_eq_of_mem (m := 7) rfl rfl (by norm_num) hs
      have hf1 : G.mirror.arity (G.mirror.locDart .fan1 u) =
          G.arity (G.locDart .fan2 (G.mirror.face u)) :=
        mirror_arity_fan_eq hG u e (by norm_num) rfl
      have hf2 : G.mirror.arity (G.mirror.locDart .fan2 u) =
          G.arity (G.locDart .fan1 (G.mirror.face u)) :=
        mirror_arity_fan_eq hG u e (by norm_num) rfl
      rw [hf1, hf2]
      tauto
    · exact iff_of_false (by tauto) (by tauto)
  | cons8 h f1 f2 f3 p ih =>
    have := ih (G.mirror.face u)
    simp only [mirrorFit, fitp, nextHat_cons8, Part.size, Function.iterate_succ_apply, and_true]
    rw [mirror_arity_spoke hG, mirror_arity_hat hG]
    by_cases hs : pr88.mem (G.arity (G.locDart .spoke (G.mirror.face u))) = true
    · have e := arity_eq_of_mem (m := 8) rfl rfl (by norm_num) hs
      have hf1 : G.mirror.arity (G.mirror.locDart .fan1 u) =
          G.arity (G.locDart .fan3 (G.mirror.face u)) :=
        mirror_arity_fan_eq hG u e (by norm_num) rfl
      have hf2 : G.mirror.arity (G.mirror.locDart .fan2 u) =
          G.arity (G.locDart .fan2 (G.mirror.face u)) :=
        mirror_arity_fan_eq hG u e (by norm_num) rfl
      have hf3 : G.mirror.arity (G.mirror.locDart .fan3 u) =
          G.arity (G.locDart .fan1 (G.mirror.face u)) :=
        mirror_arity_fan_eq hG u e (by norm_num) rfl
      rw [hf1, hf2, hf3]
      tauto
    · exact iff_of_false (by tauto) (by tauto)

private lemma mirrorFit_last (h0 : Prange) (p : Part) (u : G.Dart) (hm : mirrorFit G h0 u p) :
    p = .nil ∨ h0.mem (G.arity (G.locDart .hat (G.mirror.face^[p.size] u))) = true := by
  induction p generalizing u with
  | nil => exact Or.inl rfl
  | cons s h p ih =>
    obtain ⟨⟨-, hh, -⟩, hm⟩ := hm
    refine Or.inr ?_
    rw [Part.size, Function.iterate_succ_apply]
    rcases ih _ hm with rfl | h'
    · exact hh
    · exact h'
  | cons6 h f1 p ih =>
    obtain ⟨⟨-, hh, -, -⟩, hm⟩ := hm
    refine Or.inr ?_
    rw [Part.size, Function.iterate_succ_apply]
    rcases ih _ hm with rfl | h'
    · exact hh
    · exact h'
  | cons7 h f1 f2 p ih =>
    obtain ⟨⟨-, hh, -, -, -⟩, hm⟩ := hm
    refine Or.inr ?_
    rw [Part.size, Function.iterate_succ_apply]
    rcases ih _ hm with rfl | h'
    · exact hh
    · exact h'
  | cons8 h f1 f2 f3 p ih =>
    obtain ⟨⟨-, hh, -, -, -, -⟩, hm⟩ := hm
    refine Or.inr ?_
    rw [Part.size, Function.iterate_succ_apply]
    rcases ih _ hm with rfl | h'
    · exact hh
    · exact h'

private lemma mirror_fitp_hat (hG : G.PlainCubic) {p : Part} {u : G.Dart}
    (hp : G.mirror.fitp u p) :
    p = .nil ∨ (getHat p).mem (G.arity (G.locDart .hat u)) = true := by
  cases p with
  | nil => exact Or.inl rfl
  | cons s h p => exact Or.inr ((mirror_arity_hat hG u) ▸ hp.2.1)
  | cons6 h f1 p => exact Or.inr ((mirror_arity_hat hG u) ▸ hp.2.1)
  | cons7 h f1 f2 p => exact Or.inr ((mirror_arity_hat hG u) ▸ hp.2.1)
  | cons8 h f1 f2 f3 p => exact Or.inr ((mirror_arity_hat hG u) ▸ hp.2.1)

/-- **Mirror soundness** (Gonthier's `fitp_mirror`): in a plain cubic map, `x` fits the mirror
image of `p` exactly if and only if `x` fits `p` exactly in the mirror map. -/
theorem exactFitp_mirror {G : Hypermap} (hG : G.PlainCubic) (p : Part) (x : G.Dart) :
    G.ExactFitp x (Part.mirror p) ↔ G.mirror.ExactFitp x p := by
  unfold ExactFitp
  rw [Part.size_mirror, G.arity_mirror]
  refine and_congr_right fun hx => ?_
  have hfix : G.mirror.face^[p.size] x = x := by
    rw [← hx, ← G.arity_mirror]
    exact G.mirror.face_iterate_arity x
  have hA := fitp_mirrorRec (G := G) (getHat p) p .nil x
  rw [hfix] at hA
  have hB := mirrorFit_iff hG (getHat p) p x
  rw [nextHat_getHat, hfix] at hB
  change G.fitp x (mirrorRec (getHat p) .nil p) ↔ _
  rw [hA]
  simp only [fitp, and_true]
  rcases eq_or_ne p .nil with rfl | hne
  · simp [mirrorFit, fitp]
  constructor
  · intro hm
    have hH := (mirrorFit_last (getHat p) p x hm).resolve_left hne
    rw [hfix] at hH
    exact (hB.1 ⟨hm, hH⟩).1
  · intro hM
    exact (hB.2 ⟨hM, (mirror_fitp_hat hG hM).resolve_left hne⟩).1

/-- **Symmetric parts** (Gonthier's `fitp_sym`): in a plain cubic map, if `p` is contained in its
mirror image, then `x` fits `p` exactly in the mirror map if and only if it does in the map. -/
theorem exactFitp_mirror_of_sym {G : Hypermap} (hG : G.PlainCubic) {p : Part}
    (hp : cmpPart p (Part.mirror p) = .subset) (x : G.Dart) :
    G.mirror.ExactFitp x p ↔ G.ExactFitp x p := by
  constructor
  · intro h
    have hc := fitp_cmp h.2 (Part.mirror p)
    rw [hp] at hc
    have h' : G.mirror.ExactFitp x (Part.mirror p) := ⟨by rw [Part.size_mirror]; exact h.1, hc⟩
    have := (exactFitp_mirror hG (Part.mirror p) x).2 h'
    rwa [Part.mirror_mirror] at this
  · intro h
    have hc := fitp_cmp h.2 (Part.mirror p)
    rw [hp] at hc
    exact (exactFitp_mirror hG p x).1 ⟨by rw [Part.size_mirror]; exact h.1, hc⟩

/-! ### Converse parts -/

/-- Gonthier's `inv_face2`: `invFace2 x = edge (node (edge (node x)))`, which is `face⁻² x` in a
plain cubic map. -/
def invFace2 (G : Hypermap) (x : G.Dart) : G.Dart := G.edge (G.node (G.edge (G.node x)))

private lemma arity_mirror_face (z : G.Dart) : G.arity (G.mirror.face z) = G.arity z := by
  rw [← G.arity_face, face_mirror_face]

/-- In a plain cubic map, the fan of a spoke `edge w` of arity `k` that is farthest from its hat
lies in the hat of the next spoke: `arity (edge (face^(k-2) (edge w))) = arity (hat (face w))`. -/
private lemma arity_edge_face_sub_two (hG : G.PlainCubic) (w : G.Dart) {k : ℕ}
    (hk : G.arity (G.edge w) = k) (hk2 : 2 ≤ k) :
    G.arity (G.edge (G.face^[k - 2] (G.edge w))) = G.arity (G.locDart .hat (G.face w)) := by
  subst hk
  rw [← mirror_face_iterate hk2, edge_mirror_face_two hG, G.arity_face]
  rfl

private lemma arity_edge_mirror_face_three (w : G.Dart) {k : ℕ} (hk : G.arity (G.edge w) = k)
    (hk3 : 3 ≤ k) :
    G.arity (G.edge (G.mirror.face^[3] (G.edge w))) =
      G.arity (G.edge (G.face^[k - 3] (G.edge w))) := by
  subst hk
  rw [mirror_face_iterate hk3]

section ConverseDarts

variable (hG : G.PlainCubic) {x c : G.Dart} (hc : c = G.invFace2 (G.edge (G.face (G.face x))))
include hG hc

private lemma conv_spoke0 :
    G.arity (G.locDart .spoke c) =
      G.arity (G.locDart .hat (G.face^[3] x)) := by
  rw [← G.arity_face (G.locDart .hat (G.face^[3] x))]
  subst hc
  congr 1
  simp only [locDart, invFace2, Function.iterate_succ_apply', Function.iterate_zero_apply,
    face_eq_node_node_edge hG, hG.plain.edge_edge, hG.cubic.node_node_node]

private lemma conv_spoke1 :
    G.arity (G.locDart .spoke (G.face c)) =
      G.arity (G.locDart .spoke (G.face^[3] x)) := by
  rw [← G.arity_face (G.locDart .spoke (G.face^[3] x))]
  subst hc
  congr 1
  simp only [locDart, invFace2, Function.iterate_succ_apply', Function.iterate_zero_apply,
    face_eq_node_node_edge hG, hG.plain.edge_edge, hG.cubic.node_node_node]

private lemma conv_hat1 :
    G.arity (G.locDart .hat (G.face c)) =
      G.arity (G.locDart .fan1 (G.face^[3] x)) := by
  subst hc
  congr 1
  simp only [locDart, invFace2, Function.iterate_succ_apply', Function.iterate_zero_apply,
    face_eq_node_node_edge hG, hG.plain.edge_edge, hG.cubic.node_node_node]

private lemma conv_fan11 :
    G.arity (G.locDart .fan1 (G.face c)) =
      G.arity (G.locDart .fan2 (G.face^[3] x)) := by
  subst hc
  congr 1
  simp only [locDart, invFace2, Function.iterate_succ_apply', Function.iterate_zero_apply,
    face_eq_node_node_edge hG, hG.plain.edge_edge, hG.cubic.node_node_node]

private lemma conv_fan21 :
    G.arity (G.locDart .fan2 (G.face c)) =
      G.arity (G.locDart .fan3 (G.face^[3] x)) := by
  subst hc
  congr 1
  simp only [locDart, invFace2, Function.iterate_succ_apply', Function.iterate_zero_apply,
    face_eq_node_node_edge hG, hG.plain.edge_edge, hG.cubic.node_node_node]

private lemma conv_spoke2 :
    G.arity (G.locDart .spoke (G.face (G.face c))) =
      G.arity (G.face^[2] x) := by
  subst hc
  congr 1
  simp only [locDart, invFace2, Function.iterate_succ_apply', Function.iterate_zero_apply,
    face_eq_node_node_edge hG, hG.plain.edge_edge, hG.cubic.node_node_node]

private lemma conv_hat2 :
    G.arity (G.locDart .hat (G.face (G.face c))) =
      G.arity (G.locDart .spoke (G.face (G.face^[3] x))) := by
  subst hc
  congr 1
  simp only [locDart, invFace2, Function.iterate_succ_apply', Function.iterate_zero_apply,
    face_eq_node_node_edge hG, hG.plain.edge_edge, hG.cubic.node_node_node]

private lemma conv_fan12 :
    G.arity (G.locDart .fan1 (G.face (G.face c))) =
      G.arity (G.locDart .spoke (G.face^[5] x)) := by
  subst hc
  congr 1
  simp only [locDart, invFace2, Function.iterate_succ_apply', Function.iterate_zero_apply,
    face_eq_node_node_edge hG, hG.plain.edge_edge, hG.cubic.node_node_node]

private lemma conv_fan22 :
    G.arity (G.locDart .fan2 (G.face (G.face c))) =
      G.arity (G.locDart .spoke (G.face (G.face^[5] x))) := by
  subst hc
  congr 1
  simp only [locDart, invFace2, Function.iterate_succ_apply', Function.iterate_zero_apply,
    face_eq_node_node_edge hG, hG.plain.edge_edge, hG.cubic.node_node_node]

private lemma conv_fan32 :
    G.arity (G.locDart .fan3 (G.face (G.face c))) =
      G.arity (G.locDart .spoke (G.face (G.face (G.face^[5] x)))) := by
  subst hc
  congr 1
  simp only [locDart, invFace2, Function.iterate_succ_apply', Function.iterate_zero_apply,
    face_eq_node_node_edge hG, hG.plain.edge_edge, hG.cubic.node_node_node]

private lemma conv_spoke3 :
    G.arity (G.locDart .spoke (G.face (G.face (G.face c)))) =
      G.arity (G.locDart .spoke (G.face x)) := by
  rw [← G.arity_face (G.locDart .spoke (G.face (G.face (G.face c))))]
  subst hc
  congr 1
  simp only [locDart, invFace2, 
    face_eq_node_node_edge hG, hG.plain.edge_edge, hG.cubic.node_node_node]

private lemma conv_hat3 :
    G.arity (G.locDart .hat (G.face (G.face (G.face c)))) =
      G.arity (G.locDart .spoke x) := by
  rw [← G.arity_face (G.locDart .hat (G.face (G.face (G.face c))))]
  subst hc
  congr 1
  simp only [locDart, invFace2, Function.iterate_succ_apply', Function.iterate_zero_apply,
    face_eq_node_node_edge hG, hG.plain.edge_edge, hG.cubic.node_node_node]

private lemma conv_fan13 :
    G.arity (G.locDart .fan1 (G.face (G.face (G.face c)))) =
      G.arity (G.locDart .hat (G.face x)) := by
  subst hc
  congr 1
  simp only [locDart, invFace2, Function.iterate_succ_apply', Function.iterate_zero_apply,
    face_eq_node_node_edge hG, hG.plain.edge_edge, hG.cubic.node_node_node]

private lemma conv_fan23 :
    G.arity (G.locDart .fan2 (G.face (G.face (G.face c)))) =
      G.arity (G.locDart .fan1 (G.face x)) := by
  subst hc
  congr 1
  simp only [locDart, invFace2, Function.iterate_succ_apply', Function.iterate_zero_apply,
    face_eq_node_node_edge hG, hG.plain.edge_edge, hG.cubic.node_node_node]

private lemma conv_hat4 :
    G.arity (G.locDart .hat (G.face (G.face (G.face (G.face c))))) =
      G.arity (G.edge (G.mirror.face^[3] (G.edge (G.face x)))) := by
  rw [← G.arity_face (G.locDart .hat (G.face (G.face (G.face (G.face c)))))]
  subst hc
  congr 1
  simp only [locDart, invFace2, Function.iterate_succ_apply', Function.iterate_zero_apply,
    facePerm_symm_apply, face_eq_node_node_edge hG, hG.plain.edge_edge, hG.cubic.node_node_node]

private lemma conv_spoke4 :
    G.arity (G.locDart .spoke (G.face (G.face (G.face (G.face c))))) =
      G.arity (G.locDart .hat (G.face^[2] x)) := by
  subst hc
  congr 1
  simp only [locDart, invFace2, Function.iterate_succ_apply', Function.iterate_zero_apply,
    face_eq_node_node_edge hG, hG.plain.edge_edge, hG.cubic.node_node_node]

private lemma conv_spoke5 :
    G.arity (G.locDart .spoke (G.face (G.face (G.face (G.face (G.face c)))))) =
      G.arity (G.locDart .fan1 (G.face^[2] x)) := by
  subst hc
  congr 1
  simp only [locDart, invFace2, Function.iterate_succ_apply', Function.iterate_zero_apply,
    face_eq_node_node_edge hG, hG.plain.edge_edge, hG.cubic.node_node_node]

private lemma conv_spoke6 :
    G.arity (G.locDart .spoke (G.face (G.face (G.face (G.face (G.face (G.face c))))))) =
      G.arity (G.locDart .fan2 (G.face^[2] x)) := by
  subst hc
  congr 1
  simp only [locDart, invFace2, Function.iterate_succ_apply', Function.iterate_zero_apply,
    face_eq_node_node_edge hG, hG.plain.edge_edge, hG.cubic.node_node_node]

private lemma conv_hub :
    G.arity c =
      G.arity (G.mirror.face^[2] (G.edge (G.face^[2] x))) := by
  subst hc
  congr 1
  simp only [invFace2, Function.iterate_succ_apply', Function.iterate_zero_apply,
    facePerm_symm_apply, face_eq_node_node_edge hG]

end ConverseDarts

section ConverseSpecs

variable {x c : G.Dart}

/-- The fourth subpart of the converse part and the hat range of its fifth subpart (Gonthier's
`conv_part4`), read at the darts `face³ c` and `face⁴ c` of the new hub `c`. -/
private lemma convPart4_spec (hG : G.PlainCubicPentagonal)
    (hc : c = G.invFace2 (G.edge (G.face (G.face x)))) {p : Part} (hp : G.fitp x p) :
    (convPart4 p).1.mem (G.arity (G.locDart .hat (G.face (G.face (G.face (G.face c)))))) = true ∧
    ∀ q, G.fitp (G.face (G.face (G.face (G.face c)))) q →
      G.fitp (G.face (G.face (G.face c))) ((convPart4 p).2 q) := by
  have h59 := mem_pr59 hG.pentagonal
  have hG' := hG.toPlainCubic
  rcases p with _ | ⟨h34, h, _ | ⟨s4, f41, r⟩ | ⟨f41, h45, r⟩ | ⟨f41, f42, h45, r⟩ |
    ⟨_, _, _, _, r⟩⟩ | ⟨_, _, r⟩ | ⟨_, _, _, r⟩ | ⟨_, _, _, _, r⟩ <;>
    try exact ⟨h59 _, fun _ _ => trivial⟩
  · obtain ⟨hs0, -, hs1, hh1, -⟩ := hp
    rw [← conv_hat3 hG' hc] at hs0
    simp only [convPart4]
    split
    · rw [← conv_spoke3 hG' hc] at hs1
      exact ⟨h59 _, fun q hq => ⟨hs1, hs0, hq⟩⟩
    · have e := arity_eq_of_mem (m := 5) rfl rfl (by norm_num) hs1
      rw [← conv_spoke3 hG' hc] at hs1
      refine ⟨?_, fun q hq => ⟨hs1, hs0, hq⟩⟩
      rw [conv_hat4 hG' hc, arity_edge_mirror_face_three _ e (by norm_num)]
      exact hh1
    · rw [← conv_spoke3 hG' hc] at hs1
      rw [← conv_fan13 hG' hc] at hh1
      exact ⟨h59 _, fun q hq => ⟨hs1, hs0, hh1, hq⟩⟩
    · rw [← conv_spoke3 hG' hc] at hs1
      rw [← conv_fan13 hG' hc] at hh1
      exact ⟨h59 _, fun q hq => ⟨hs1, hs0, hh1, h59 _, hq⟩⟩
    · exact ⟨h59 _, fun _ _ => trivial⟩
  · obtain ⟨hs0, -, hs1, hh1, hf1, -⟩ := hp
    have e := arity_eq_of_mem (m := 6) rfl rfl (by norm_num) hs1
    rw [← conv_hat3 hG' hc] at hs0
    rw [← conv_spoke3 hG' hc] at hs1
    rw [← conv_fan13 hG' hc] at hh1
    refine ⟨?_, fun q hq => ⟨hs1, hs0, hh1, hq⟩⟩
    rw [conv_hat4 hG' hc, arity_edge_mirror_face_three _ e (by norm_num)]
    exact hf1
  · obtain ⟨hs0, -, hs1, hh1, hf1, hf2, -⟩ := hp
    have e := arity_eq_of_mem (m := 7) rfl rfl (by norm_num) hs1
    rw [← conv_hat3 hG' hc] at hs0
    rw [← conv_spoke3 hG' hc] at hs1
    rw [← conv_fan13 hG' hc] at hh1
    rw [← conv_fan23 hG' hc] at hf1
    refine ⟨?_, fun q hq => ⟨hs1, hs0, hh1, hf1, hq⟩⟩
    rw [conv_hat4 hG' hc, arity_edge_mirror_face_three _ e (by norm_num)]
    exact hf2

/-- The hub range and the fifth subpart of the converse part (Gonthier's `conv_part5`), read at
the new hub `c` and at its dart `face⁴ c`. -/
private lemma convPart5_spec (hG : G.PlainCubicPentagonal)
    (hc : c = G.invFace2 (G.edge (G.face (G.face x)))) {r : Part} {h45 : Prange}
    (hr : G.fitp (G.face^[2] x) r)
    (hh : h45.mem (G.arity (G.locDart .hat (G.face (G.face (G.face (G.face c)))))) = true) :
    (convPart5 h45 r).1.mem (G.arity c) = true ∧
      G.fitp (G.face (G.face (G.face (G.face c)))) (convPart5 h45 r).2 := by
  have h59 := mem_pr59 hG.pentagonal
  have hG' := hG.toPlainCubic
  have hhub : G.arity c = G.arity (G.locDart .spoke (G.face^[2] x)) := by
    rw [conv_hub hG' hc, Function.iterate_succ_apply', arity_mirror_face,
      Function.iterate_succ_apply', arity_mirror_face]
    rfl
  rcases r with _ | ⟨u, s5, r⟩ | ⟨_, _, r⟩ | ⟨s5, s6, s7, r⟩ | ⟨_, _, _, _, r⟩ <;>
    try exact ⟨h59 _, trivial⟩
  · obtain ⟨hu, hs5, -⟩ := hr
    rw [← hhub] at hu
    rw [← conv_spoke4 hG' hc] at hs5
    exact ⟨hu, hs5, hh, trivial⟩
  · obtain ⟨h7, hs5, hs6, hs7, -⟩ := hr
    rw [← hhub] at h7
    rw [← conv_spoke4 hG' hc] at hs5
    rw [← conv_spoke5 hG' hc] at hs6
    rw [← conv_spoke6 hG' hc] at hs7
    exact ⟨h7, hs5, hh, hs6, h59 _, hs7, h59 _, trivial⟩

/-- The first two subparts of the converse part and the hat range of its third subpart
(Gonthier's `conv_part12`), read at the new hub `c` and at its dart `face² c`. -/
private lemma convPart12_spec (hG : G.PlainCubicPentagonal)
    (hc : c = G.invFace2 (G.edge (G.face (G.face x)))) {r : Part}
    (hr : G.fitp (G.face^[3] x) r) :
    (convPart12 r).1.mem (G.arity (G.locDart .hat (G.face (G.face c)))) = true ∧
      ∀ q, G.fitp (G.face (G.face c)) q → G.fitp c ((convPart12 r).2 q) := by
  have h59 := mem_pr59 hG.pentagonal
  have hG' := hG.toPlainCubic
  rcases r with _ | ⟨s2, s1, _ | ⟨h23, f2, r⟩ | ⟨_, _, r⟩ | ⟨_, _, _, r⟩ | ⟨_, _, _, _, r⟩⟩ |
    ⟨s1, h12, _ | ⟨h23, f21, r⟩ | ⟨_, _, r⟩ | ⟨_, _, _, r⟩ | ⟨_, _, _, _, r⟩⟩ |
    ⟨s1, h12, f21, _ | ⟨h23, f22, r⟩ | ⟨_, _, r⟩ | ⟨_, _, _, r⟩ | ⟨_, _, _, _, r⟩⟩ |
    ⟨_, _, _, _, r⟩ <;>
    try exact ⟨h59 _, fun _ _ => trivial⟩
  · obtain ⟨hs2, hs1, hh23, hf2, -⟩ := hr
    have hs2' := hs2
    rw [← conv_spoke1 hG' hc] at hs2'
    rw [← conv_spoke0 hG' hc] at hs1
    rw [← conv_hat2 hG' hc] at hh23
    simp only [convPart12]
    split
    · exact ⟨hh23, fun q hq => ⟨hs1, h59 _, hs2', h59 _, hq⟩⟩
    · have e := arity_eq_of_mem (m := 5) rfl rfl (by norm_num) hs2
      rw [← arity_edge_face_sub_two hG' _ e (by norm_num)] at hf2
      exact ⟨hh23, fun q hq => ⟨hs1, h59 _, hs2', by rw [conv_hat1 hG' hc]; exact hf2, hq⟩⟩
    · have e := arity_eq_of_mem (m := 6) rfl rfl (by norm_num) hs2
      rw [← arity_edge_face_sub_two hG' _ e (by norm_num)] at hf2
      exact ⟨hh23, fun q hq =>
        ⟨hs1, h59 _, hs2', h59 _, by rw [conv_fan11 hG' hc]; exact hf2, hq⟩⟩
    · have e := arity_eq_of_mem (m := 7) rfl rfl (by norm_num) hs2
      rw [← arity_edge_face_sub_two hG' _ e (by norm_num)] at hf2
      exact ⟨hh23, fun q hq =>
        ⟨hs1, h59 _, hs2', h59 _, h59 _, by rw [conv_fan21 hG' hc]; exact hf2, hq⟩⟩
    · exact ⟨h59 _, fun _ _ => trivial⟩
  · obtain ⟨hs2, hs1, hh12, hh23, hf21, -⟩ := hr
    have e := arity_eq_of_mem (m := 6) rfl rfl (by norm_num) hs2
    rw [← arity_edge_face_sub_two hG' _ e (by norm_num)] at hf21
    rw [← conv_spoke1 hG' hc] at hs2
    rw [← conv_spoke0 hG' hc] at hs1
    rw [← conv_hat2 hG' hc] at hh23
    rw [← conv_hat1 hG' hc] at hh12
    exact ⟨hh23, fun q hq => ⟨hs1, h59 _, hs2, hh12, by rw [conv_fan11 hG' hc]; exact hf21, hq⟩⟩
  · obtain ⟨hs2, hs1, hh12, hf21, hh23, hf22, -⟩ := hr
    have e := arity_eq_of_mem (m := 7) rfl rfl (by norm_num) hs2
    rw [← arity_edge_face_sub_two hG' _ e (by norm_num)] at hf22
    rw [← conv_spoke1 hG' hc] at hs2
    rw [← conv_spoke0 hG' hc] at hs1
    rw [← conv_hat2 hG' hc] at hh23
    rw [← conv_hat1 hG' hc] at hh12
    rw [← conv_fan11 hG' hc] at hf21
    exact ⟨hh23, fun q hq =>
      ⟨hs1, h59 _, hs2, hh12, hf21, by rw [conv_fan21 hG' hc]; exact hf22, hq⟩⟩

/-- The third subpart of the converse part, whose spoke is the old hub (Gonthier's
`conv_part3`), read at the dart `face² c` of the new hub `c`. -/
private lemma convPart3_spec (hG : G.PlainCubicPentagonal)
    (hc : c = G.invFace2 (G.edge (G.face (G.face x)))) {r q : Part} {h23 : Prange}
    (hr : G.fitp (G.face^[5] x) r) (hn : G.arity x = 5 + r.size)
    (hh : h23.mem (G.arity (G.locDart .hat (G.face (G.face c)))) = true)
    (hq : G.fitp (G.face (G.face (G.face c))) q) :
    G.fitp (G.face (G.face c)) (convPart3 h23 r q) := by
  have hG' := hG.toPlainCubic
  have hs : G.arity (G.locDart .spoke (G.face (G.face c))) = 5 + r.size := by
    rw [conv_spoke2 hG' hc, G.arity_face_iterate, hn]
  rcases r with _ | ⟨f31, _, _ | ⟨f32, _, _ | ⟨f33, _, _ | ⟨_, _, r⟩ | ⟨_, _, r⟩ | ⟨_, _, _, r⟩ |
    ⟨_, _, _, _, r⟩⟩ | ⟨_, _, r⟩ | ⟨_, _, _, r⟩ | ⟨_, _, _, _, r⟩⟩ | ⟨_, _, r⟩ | ⟨_, _, _, r⟩ |
    ⟨_, _, _, _, r⟩⟩ | ⟨_, _, r⟩ | ⟨_, _, _, r⟩ | ⟨_, _, _, _, r⟩ <;>
    try exact trivial
  · exact ⟨by rw [hs]; rfl, hh, hq⟩
  · exact ⟨by rw [hs]; rfl, hh, hq⟩
  · obtain ⟨hf31, -, hf32, -, -⟩ := hr
    rw [← conv_fan12 hG' hc] at hf31
    rw [← conv_fan22 hG' hc] at hf32
    simp only [convPart3]
    split
    · exact ⟨by rw [hs]; rfl, hh, hq⟩
    · exact ⟨by rw [hs]; rfl, hh, hf31, hf32, hq⟩
  · obtain ⟨hf31, -, hf32, -, hf33, -, -⟩ := hr
    rw [← conv_fan12 hG' hc] at hf31
    rw [← conv_fan22 hG' hc] at hf32
    rw [← conv_fan32 hG' hc] at hf33
    exact ⟨by rw [hs]; rfl, hh, hf31, hf32, hf33, hq⟩

end ConverseSpecs

/-- **Converse soundness** (Gonthier's `fitp_converse`): in a plain cubic pentagonal map, if `x`
fits `p` exactly, then the dart `invFace2 (edge (face (face x)))` of the third spoke, read as a
new hub, tightly fits the converse part of `p`. -/
theorem tightFitp_converse {G : Hypermap} (hG : G.PlainCubicPentagonal) {p : Part} {x : G.Dart}
    (hx : G.ExactFitp x p) :
    G.TightFitp (G.invFace2 (G.edge (G.face (G.face x)))) (Part.converse p) := by
  obtain ⟨hn, hp⟩ := hx
  have h4 := convPart4_spec hG rfl hp
  have h5 := convPart5_spec hG rfl (fitp_drop 2 hp) h4.1
  have h12 := convPart12_spec hG rfl (fitp_drop 3 hp)
  have hsz : G.arity x = 5 + (Part.drop 5 p).size := by
    have := hG.pentagonal x
    rw [Part.size_drop]
    omega
  have h3 := convPart3_spec hG rfl (fitp_drop 5 hp) hsz h12.1 (h4.2 _ h5.2)
  exact ⟨h5.1, h12.2 _ h3⟩

end Hypermap

end MetaMathlibExt.FourColor
