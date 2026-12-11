/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/cfmap.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/

module

public import Mathlib.Data.List.Basic
public import MathlibExt.Combinatorics.FourColor.Hypermap
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Data.Fintype.Option

/-!
# Configuration construction programs

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`cfmap.v`).

Configuration maps are entered as small linear construction programs. Starting from a basic
U-shaped map, a program builds a sequence of concentric quasi-cubic maps, alternately rotating the
perimeter and adding one outer node and a new region (a `Y` step) or two adjacent outer nodes,
which close up a region and start a new one (an `H` step). The program is read right to left.

This file holds the data side of `cfmap.v`: the steps, programs, configuration records with their
symmetry and contract annotations, the well-formedness tests, the ring and kernel sizes, and the
face masks with their adjacency transformer, the hypermap constructions of the steps, the map
`cpmap cp` of a program, the ring of a configuration and the kernel transversal. Their lemmas are
in `MathlibExt.Combinatorics.FourColor.CfMapLemmas`.

## Main definitions

* `MetaMathlibExt.FourColor.CpStep`: one construction step (`r n`, `r'`, `y`, `h`, `u`, `k`, `a`).
* `MetaMathlibExt.FourColor.Cprog`: a construction program, a list of steps read right to left.
* `MetaMathlibExt.FourColor.Config`: a configuration: program, contract and symmetry flag.
* `MetaMathlibExt.FourColor.cubicProg`, `MetaMathlibExt.FourColor.configProg`: well-formedness.
* `MetaMathlibExt.FourColor.cprsize`, `MetaMathlibExt.FourColor.cpksize`: ring and kernel sizes.
* `MetaMathlibExt.FourColor.Cfmask`, `MetaMathlibExt.FourColor.cpadj`: face masks and adjacency.
* `cprog% s₁ … sₙ` and `config% [*] s₁ … sₙ`: Gonthier's `Cprog` and `Config` concrete syntax.

## References

* G. Gonthier, *Formal proof — the four-color theorem*, Notices Amer. Math. Soc. 55 (2008),
  1382–1393; the Coq development math-comp/fourcolor.
* N. Robertson, D. P. Sanders, P. D. Seymour, R. Thomas, *The four-colour theorem*, J. Combin.
  Theory Ser. B 70 (1997), 2–44.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- **Configuration construction steps** (Gonthier's `cpstep`). A step is one of
`r n` (rotate the outer ring by `n` positions; no-op on overflow), `r'` (rotate back by one),
`y` (new `Y` junction and face), `h` (new `H` junction and face, closing an inner face),
`u` (new face with no junction, a U-shaped loop), `k` (new `K` junction closing off a face) and
`a` (inverted-V junction merging the two neighbours of a face). -/
inductive CpStep where
  /-- Rotation of the outer ring by `n` positions. -/
  | r (n : ℕ)
  /-- Single-step reverse rotation. -/
  | r'
  /-- New `Y` junction and face. -/
  | y
  /-- New `H` junction and face, closing an inner face. -/
  | h
  /-- New face without junctions (a U-shaped loop). -/
  | u
  /-- New `K` (inverted `Y`) junction, closing off a face. -/
  | k
  /-- Inverted-V junction, merging the neighbours of a face. -/
  | a
  deriving DecidableEq, Repr

/-- **Configuration construction programs** (Gonthier's `cprog`): a list of steps
`[s₁, …, sₙ]`, interpreted right to left, starting from the U-shaped two-dart map. -/
abbrev Cprog := List CpStep

/-- **Cubic programs** (Gonthier's `cubic_prog`): `cubicProg cp = true` if and only if every step
of `cp` is an `r n`, `u`, `y` or `h` step. -/
def cubicProg : Cprog → Bool
  | [] => true
  | .r _ :: cp => cubicProg cp
  | .u :: cp => cubicProg cp
  | .y :: cp => cubicProg cp
  | .h :: cp => cubicProg cp
  | _ :: _ => false

/-- **Configurations** (Gonthier's `config`): a construction program `prog`, the reducibility
contract `contractRef` (indices of the contract edges in the construction), and the symmetry
flag `sym` (set for maps whose reflection need not be checked when scanning for reducible
patterns). -/
structure Config where
  /-- Symmetry flag (Gonthier's `cfsym`). -/
  sym : Bool
  /-- Reducibility contract, as indices of contract edges (Gonthier's `cfcontract_ref`). -/
  contractRef : List ℕ
  /-- Construction program (Gonthier's `cfprog`). -/
  prog : Cprog
  deriving DecidableEq, Repr

/-- **Configuration programs** (Gonthier's `config_prog`): `configProg cp = true` if and only if
`cp` consists of `r n`, `y` and `h` steps only and its last step is `y`, so the construction
starts with a `Y` step. -/
def configProg : Cprog → Bool
  | .r _ :: cp => configProg cp
  | [.y] => true
  | .y :: cp => configProg cp
  | .h :: cp => configProg cp
  | _ => false

/-- **Configuration programs are cubic** (Gonthier's `config_prog_cubic`): if
`configProg cp = true` then `cubicProg cp = true`. -/
theorem cubicProg_of_configProg {cp : Cprog} (hcp : configProg cp = true) :
    cubicProg cp = true := by
  induction cp with
  | nil => simp [configProg] at hcp
  | cons s cp ih =>
    cases s <;> cases cp <;> simp_all [configProg, cubicProg]

/-- **Parsing the configuration syntax** (Gonthier's `parse_config`): the leading rotation steps
`r i₁, …, r iₘ` of the step list `cp` form the contract `[i₁, …, iₘ]` (appended to the reversed
accumulator `cc`), and the rest of `cp` is the program:
`parseConfig sym cc (r i :: cp) = parseConfig sym (i :: cc) cp`, and otherwise
`parseConfig sym cc cp = ⟨sym, cc.reverse, cp⟩`. -/
def parseConfig (sym : Bool) (cc : List ℕ) : Cprog → Config
  | .r i :: cp => parseConfig sym (i :: cc) cp
  | cp => ⟨sym, cc.reverse, cp⟩

/-- **Sequence rotation** (mathcomp's `rot`): `rot n l = l.drop n ++ l.take n`; unlike
`List.rotate`, it is the identity when `n ≥ l.length` instead of rotating modulo the length. -/
def rot {α : Type*} (n : ℕ) (l : List α) : List α := l.drop n ++ l.take n

/-- **Right rotation** (mathcomp's `rotr`): `rotr n l = rot (l.length - n) l`, the identity when
`n ≥ l.length`. -/
def rotr {α : Type*} (n : ℕ) (l : List α) : List α := rot (l.length - n) l

/-- **Halving long rings** (Gonthier's `sub2ifgt2`): `sub2ifgt2 (n + 3) = n + 1`, and
`sub2ifgt2 n = n` for `n ≤ 2`. -/
def sub2ifgt2 : ℕ → ℕ
  | n + 3 => n + 1
  | n => n

/-- **Ring size of a program** (Gonthier's `cprsize`): the size of the outer ring of the map
built by a program, `cprsize [] = 2`, `cprsize (y :: cp) = cprsize cp + 1`,
`cprsize (u :: cp) = cprsize cp + 2`, `cprsize (k :: cp) = (cprsize cp - 2) + 1`,
`cprsize (a :: cp) = sub2ifgt2 (cprsize cp)`, and every other step keeps the size. -/
def cprsize : Cprog → ℕ
  | [] => 2
  | .y :: cp => cprsize cp + 1
  | .u :: cp => cprsize cp + 2
  | .k :: cp => (cprsize cp - 2) + 1
  | .a :: cp => sub2ifgt2 (cprsize cp)
  | _ :: cp => cprsize cp

/-- **Kernel size of a program** (Gonthier's `cpksize`): the number of `h` steps of the program,
which, for a configuration program, is the number of faces of its map not incident to its
ring. -/
def cpksize : Cprog → ℕ
  | [] => 0
  | .h :: cp => cpksize cp + 1
  | _ :: cp => cpksize cp

/-- **Face masks** (Gonthier's `cfmask`): a pair of bit lists `ring` and `kernel`, selecting
faces of a configuration map among its ring faces and its kernel faces respectively. -/
structure Cfmask where
  /-- Selection bits for the ring faces. -/
  ring : List Bool
  /-- Selection bits for the kernel faces. -/
  kernel : List Bool
  deriving DecidableEq, Repr

/-- **Proper masks** (Gonthier's `proper_cpmask`): a mask is proper for a program `cp` if its ring
part has length `cprsize cp` and its kernel part has length `cpksize cp`. -/
def properCpmask (cp : Cprog) (cm : Cfmask) : Bool :=
  cm.ring.length == cprsize cp && cm.kernel.length == cpksize cp

/-- **Single kernel face masks** (Gonthier's `cfmask1`): the mask selecting only the `i`-th
kernel face: all ring bits false, and kernel bit `j` true exactly when `j = i`. -/
def cfmask1 (cp : Cprog) (i : ℕ) : Cfmask :=
  ⟨List.replicate (cprsize cp) false, (List.range (cpksize cp)).map (· == i)⟩

/-- **Adjacency of face masks** (Gonthier's `cpadj`): for a program with `r`, `y` and `h` steps
only, `cpadj cm cp` is the mask of the faces adjacent to some face selected by `cm`, computed by
running the program right to left; the defining equations are those of Gonthier's `cpadj`, one per
step kind, and ill-formed inputs are returned unchanged. -/
def cpadj : Cfmask → Cprog → Cfmask
  | ⟨mr, mk⟩, .r n :: cp =>
      let cm' := cpadj ⟨rotr n mr, mk⟩ cp
      ⟨rot n cm'.ring, cm'.kernel⟩
  | ⟨b0 :: b1 :: b2 :: mr, mk⟩, .y :: cp =>
      match cpadj ⟨b0 :: b2 :: mr, mk⟩ cp with
      | ⟨a0 :: a2 :: mr', mk'⟩ => ⟨(a0 || b1) :: (b0 || b2) :: (a2 || b1) :: mr', mk'⟩
      | _ => ⟨b0 :: b1 :: b2 :: mr, mk⟩
  | ⟨b0 :: b1 :: mr, b1' :: mk⟩, .h :: cp =>
      match cpadj ⟨b0 :: b1' :: mr, mk⟩ cp with
      | ⟨a0 :: a1 :: mr', mk'⟩ =>
          ⟨(a0 || b1) :: (b0 || b1' || mr.headD b0) ::
              (match mr' with
                | a2 :: mr'' => (a2 || b1) :: mr''
                | [] => []),
            (a1 || b1) :: mk'⟩
      | _ => ⟨b0 :: b1 :: mr, b1' :: mk⟩
  | ⟨[b0, b1], []⟩, [] => ⟨[b1, b0], []⟩
  | cm, _ => cm

/-! ### Concrete syntax

Gonthier's `ConfigSyntax`: a numeral `n` stands for the step `r n`, and the identifiers `H`, `Y`
and `U` for the steps `h`, `y` and `u`. `cprog% H 3 H 2 Y Y` is the program
`[h, r 3, h, r 2, y, y]`; `config% * 1 2 H 2 H Y` is `parseConfig true [] [r 1, r 2, h, r 2, h, y]`,
the symmetric configuration with contract `[1, 2]` and program `[h, r 2, h, y]`, and `config%`
without `*` sets the symmetry flag to `false`. -/

/-- Gonthier's `Cprog s₁ … sₙ` syntax for construction programs. -/
syntax (name := cprogStx) "cprog%" (num <|> ident)* : term

/-- Gonthier's `Config s₁ … sₙ` and `Config* s₁ … sₙ` syntax for configurations. -/
syntax (name := configStx) "config%" ("*")? (num <|> ident)* : term

macro_rules
  | `(cprog% $xs*) => do
    let steps ← xs.mapM fun x => do
      match x.raw.isNatLit? with
      | some n => `(CpStep.r $(Lean.quote n))
      | none =>
        match x.raw.getId.toString with
        | "H" => `(CpStep.h)
        | "Y" => `(CpStep.y)
        | "U" => `(CpStep.u)
        | _ => Lean.Macro.throwErrorAt x "expected a numeral or one of H, Y, U"
    `(([$steps,*] : Cprog))

macro_rules
  | `(config% * $xs*) => `(parseConfig true [] (cprog% $xs*))
  | `(config% $xs*) => `(parseConfig false [] (cprog% $xs*))

/-! ### Configuration maps

The map built by a construction program, as a hypermap with a reference dart on its outer ring
(Gonthier's `pointed_map`), and the hypermap constructions implementing each step. -/

/-- **Pointed maps** (Gonthier's `pointed_map`): a hypermap `map` with a reference dart `pt`. -/
structure PointedMap where
  /-- The hypermap. -/
  map : Hypermap
  /-- The reference dart. -/
  pt : map.Dart

/-- **Orbit lists** (mathcomp's `orbit`): `orbitList f x = [x, f x, …, f^[n-1] x]` with
`n = minimalPeriod f x`. -/
noncomputable def orbitList {α : Type*} (f : α → α) (x : α) : List α :=
  (List.range (Function.minimalPeriod f x)).map fun i => f^[i] x

namespace Hypermap

variable (G : Hypermap) (x₀ : G.Dart)

/-- **The ring of a configuration** (Gonthier's `cpring`): the reversed node orbit of
`node (node x₀)`, `cpring x₀ = reverse (orbitList node (node (node x₀)))`; when nontrivial it
starts `node x₀ :: x₀ :: …`. -/
noncomputable def cpring : List G.Dart := (orbitList G.node (G.node (G.node x₀))).reverse

/-- **Proper rings** (Gonthier's `proper_cpring`): `x₀ ≠ node x₀`, so `cpring x₀` has more
than one dart. -/
def ProperCpring : Prop := x₀ ≠ G.node x₀

/-- **Long rings** (Gonthier's `long_cpring`): `face (edge x₀) ≠ node x₀`, so `cpring x₀` has
more than two darts. -/
def LongCpring : Prop := G.face (G.edge x₀) ≠ G.node x₀

/-- **Rotation step** (Gonthier's `ecpR`): the same map with reference dart
`node^[order - n] x₀`, where `order = minimalPeriod node x₀`; it rotates the ring by `n`. -/
@[reducible] noncomputable def ecpR (n : ℕ) : PointedMap :=
  ⟨G, G.node^[Function.minimalPeriod G.node x₀ - n] x₀⟩

open Classical in
/-- Edge function of the merge step (Gonthier's `ecpA_edge`). -/
noncomputable def ecpAEdge (x : G.Dart) : G.Dart :=
  if ¬ G.cface (G.edge x₀) (G.node x₀) then G.edge x else
  if x = x₀ then G.edge (G.node (G.node x₀)) else
  if x = G.node (G.node x₀) then G.edge x₀ else G.edge x

/-- Node function of the merge step (Gonthier's `ecpA_node`). -/
def ecpANode (x : G.Dart) : G.Dart :=
  if x = G.node x₀ then x₀ else
  if G.node x = x₀ then G.node (G.node x₀) else G.node x

open Classical in
/-- Face function of the merge step (Gonthier's `ecpA_face`). -/
noncomputable def ecpAFace (x : G.Dart) : G.Dart :=
  if G.cface (G.edge x₀) (G.node x₀) then G.face x else
  if x = G.edge x₀ then G.node x₀ else
  if G.face x = G.node x₀ then G.face (G.edge x₀) else G.face x

theorem ecpA_node_face_edge (x : G.Dart) :
    G.ecpANode x₀ (G.ecpAFace x₀ (G.ecpAEdge x₀ x)) = x := by
  have nfe := G.node_face_edge
  have fen := G.face_edge_node
  by_cases hc : G.cface (G.edge x₀) (G.node x₀)
  · have hF : ∀ y, G.ecpAFace x₀ y = G.face y := fun y => by simp [ecpAFace, hc]
    rw [hF]
    by_cases h1 : x = x₀
    · subst h1
      simp [ecpAEdge, hc, ecpANode, fen]
    · by_cases h2 : x = G.node (G.node x₀)
      · have hz : G.face (G.edge x₀) ≠ G.node x₀ := by
          intro hz; apply h1; rw [h2, ← hz, nfe]
        have h1' : G.node (G.node x₀) ≠ x₀ := h2 ▸ h1
        subst h2
        simp only [ecpAEdge, hc, not_true_eq_false, ↓reduceIte, h1', ecpANode, hz, nfe]
      · have e1 : G.ecpAEdge x₀ x = G.edge x := by simp [ecpAEdge, hc, h1, h2]
        rw [e1]
        have hz : G.face (G.edge x) ≠ G.node x₀ := by
          intro hz; apply h2; rw [← hz, nfe]
        simp [ecpANode, hz, nfe, h1]
  · have e1 : G.ecpAEdge x₀ x = G.edge x := by simp [ecpAEdge, hc]
    rw [e1]
    by_cases h1 : x = x₀
    · subst h1
      simp [ecpAFace, hc, ecpANode]
    · have h1' : G.edge x ≠ G.edge x₀ := fun h => h1 (G.edge_injective h)
      by_cases h2 : G.face (G.edge x) = G.node x₀
      · have hz : G.face (G.edge x₀) ≠ G.node x₀ := by
          intro hz; exact hc ⟨1, by simp [hz]⟩
        have hx : G.node (G.node x₀) = x := by rw [← h2, nfe]
        simp [ecpAFace, hc, h1', h2, ecpANode, hz, nfe, hx]
      · have hx : G.node (G.face (G.edge x)) ≠ x₀ := by rw [nfe]; exact h1
        simp [ecpAFace, hc, h1', h2, ecpANode, nfe, h1]

/-- **The merge step map** (Gonthier's `ecpA_map`): the hypermap on the darts of `G` with
functions `ecpAEdge`, `ecpANode`, `ecpAFace`. -/
@[reducible] noncomputable def ecpAMap : Hypermap where
  Dart := G.Dart
  edge := G.ecpAEdge x₀
  node := G.ecpANode x₀
  face := G.ecpAFace x₀
  node_face_edge := G.ecpA_node_face_edge x₀

/-- **Merge step** (Gonthier's `ecpA`): the merge map pointed at
`face' (edge' (face (edge x₀)))`, where `edge'` and `face'` are the edge and face functions of
the merge map. -/
@[reducible] noncomputable def ecpA : PointedMap :=
  ⟨G.ecpAMap x₀, (G.ecpAMap x₀).face ((G.ecpAMap x₀).edge (G.face (G.edge x₀)))⟩

end Hypermap

/-- **Extended darts** (Gonthier's `ecp_dart`): the darts of a map plus two new darts `icpX` and
`icpXe` (the latter being the edge of the former). -/
inductive EcpDart (α : Type) where
  /-- The new reference dart. -/
  | icpX
  /-- The edge of the new reference dart. -/
  | icpXe
  /-- An old dart. -/
  | icp (a : α)
  deriving DecidableEq

namespace EcpDart

/-- `EcpDart α ≃ Option (Option α)`: `icpX ↦ none`, `icpXe ↦ some none`, `icp a ↦ some (some a)`. -/
def equivOption (α : Type) : EcpDart α ≃ Option (Option α) where
  toFun
    | icpX => none
    | icpXe => some none
    | icp a => some (some a)
  invFun
    | none => icpX
    | some none => icpXe
    | some (some a) => icp a
  left_inv u := by cases u <;> rfl
  right_inv u := by rcases u with _ | _ | _ <;> rfl

instance (α : Type) [Fintype α] : Fintype (EcpDart α) := Fintype.ofEquiv _ (equivOption α).symm

theorem icp_injective {α : Type} : Function.Injective (icp : α → EcpDart α) :=
  fun _ _ h => by cases h; rfl

end EcpDart

namespace Hypermap

variable (G : Hypermap) (x₀ : G.Dart)

open EcpDart

/-- Edge function of the extended maps (Gonthier's `ecp_edge`): `icpX ↔ icpXe`, and
`icp x ↦ icp (edge x)`. -/
def ecpEdge : EcpDart G.Dart → EcpDart G.Dart
  | icpX => icpXe
  | icpXe => icpX
  | icp x => icp (G.edge x)

/-- Node function of the `U` step (Gonthier's `ecpU_node`). -/
def ecpUNode : EcpDart G.Dart → EcpDart G.Dart
  | icpX => icpXe
  | icpXe => icp (G.node (G.node x₀))
  | icp y => if y = G.node x₀ then icpX else icp (G.node y)

/-- Face function of the `U` step (Gonthier's `ecpU_face`). -/
def ecpUFace : EcpDart G.Dart → EcpDart G.Dart
  | icpX => icpX
  | icpXe => icp (G.node x₀)
  | icp y => if G.face y = G.node x₀ then icpXe else icp (G.face y)

theorem ecpU_node_face_edge (x : EcpDart G.Dart) :
    G.ecpUNode x₀ (G.ecpUFace x₀ (G.ecpEdge x)) = x := by
  rcases x with _ | _ | x
  · simp [ecpEdge, ecpUFace, ecpUNode]
  · simp [ecpEdge, ecpUFace, ecpUNode]
  · by_cases h : G.face (G.edge x) = G.node x₀
    · simp only [ecpEdge, ecpUFace, h, ↓reduceIte, ecpUNode]
      rw [← h, G.node_face_edge]
    · simp only [ecpEdge, ecpUFace, h, ↓reduceIte, ecpUNode, G.node_face_edge]

/-- **The `U` step map** (Gonthier's `ecpU_map`): a new face of two darts glued to the ring. -/
@[reducible] def ecpUMap : Hypermap where
  Dart := EcpDart G.Dart
  edge := G.ecpEdge
  node := G.ecpUNode x₀
  face := G.ecpUFace x₀
  node_face_edge := G.ecpU_node_face_edge x₀

/-- **The `U` step** (Gonthier's `ecpU`): the `U` map pointed at `icpX`. -/
@[reducible] def ecpU : PointedMap := ⟨G.ecpUMap x₀, icpX⟩

/-- The injection of `G` into the `U` map (Gonthier's `icpU`). -/
@[reducible] def icpU : G.Dart → (G.ecpUMap x₀).Dart := icp

open Classical in
/-- Node function of the `N` step (Gonthier's `ecpN_node`). -/
noncomputable def ecpNNode : EcpDart G.Dart → EcpDart G.Dart
  | icpX => if G.LongCpring x₀ then icp (G.node x₀) else icpX
  | icpXe => icp (G.face (G.edge x₀))
  | icp y => if y = x₀ then icpXe else if G.node (G.node y) = x₀ then icpX else icp (G.node y)

open Classical in
/-- Face function of the `N` step (Gonthier's `ecpN_face`). -/
noncomputable def ecpNFace : EcpDart G.Dart → EcpDart G.Dart
  | icpX => icp x₀
  | icpXe => if G.LongCpring x₀ then icp (G.face (G.edge (G.face (G.edge x₀)))) else icpX
  | icp y => if y = G.edge (G.face (G.edge x₀)) then icpXe else
      if y = G.edge (G.node x₀) then icpX else icp (G.face y)

theorem ecpN_node_face_edge (x : EcpDart G.Dart) :
    G.ecpNNode x₀ (G.ecpNFace x₀ (G.ecpEdge x)) = x := by
  have nfe := G.node_face_edge
  rcases x with _ | _ | x
  · by_cases hl : G.LongCpring x₀
    · have h1 : G.face (G.edge (G.face (G.edge x₀))) ≠ x₀ := by
        intro h; apply hl
        have := congrArg G.node h
        rwa [nfe] at this
      have h2 : G.node (G.node (G.face (G.edge (G.face (G.edge x₀))))) = x₀ := by rw [nfe, nfe]
      simp [ecpEdge, ecpNFace, hl, ecpNNode, h1, h2]
    · simp [ecpEdge, ecpNFace, hl, ecpNNode]
  · simp [ecpEdge, ecpNFace, ecpNNode]
  · by_cases h1 : x = G.face (G.edge x₀)
    · subst h1
      simp [ecpEdge, ecpNFace, ecpNNode]
    · have h1' : G.edge x ≠ G.edge (G.face (G.edge x₀)) := fun h => h1 (G.edge_injective h)
      by_cases h2 : x = G.node x₀
      · subst h2
        have hl : G.LongCpring x₀ := fun h => h1 h.symm
        simp [ecpEdge, ecpNFace, ecpNNode, h1', hl]
      · have h2' : G.edge x ≠ G.edge (G.node x₀) := fun h => h2 (G.edge_injective h)
        have h3 : G.face (G.edge x) ≠ x₀ := by
          intro h; apply h2; rw [← h, nfe]
        have h4 : G.node x ≠ x₀ := by
          intro h; apply h1
          apply G.node_injective; rw [h, nfe]
        simp [ecpEdge, ecpNFace, ecpNNode, h1', h2', h3, h4, nfe]

/-- **The `N` step map** (Gonthier's `ecpN_map`): a new node closing the face at the left of the
ring head. -/
@[reducible] noncomputable def ecpNMap : Hypermap where
  Dart := EcpDart G.Dart
  edge := G.ecpEdge
  node := G.ecpNNode x₀
  face := G.ecpNFace x₀
  node_face_edge := G.ecpN_node_face_edge x₀

/-- **The `N` step** (Gonthier's `ecpN`): the `N` map pointed at `icpX`. -/
@[reducible] noncomputable def ecpN : PointedMap := ⟨G.ecpNMap x₀, icpX⟩

/-- The injection of `G` into the `N` map (Gonthier's `icpN`). -/
@[reducible] def icpN : G.Dart → (G.ecpNMap x₀).Dart := icp

/-- **Reverse rotation step** (Gonthier's `ecpR'`): `ecpR (order - 1)`, a rotation by one
position backwards. -/
@[reducible] noncomputable def ecpR' : PointedMap :=
  G.ecpR x₀ (Function.minimalPeriod G.node x₀ - 1)

/-- **The `K` step** (Gonthier's `ecpK`): `ecpR 1 (ecpN (ecpR' x₀))`. -/
@[reducible] noncomputable def ecpK : PointedMap :=
  let p := G.ecpR' x₀
  let q := p.map.ecpN p.pt
  q.map.ecpR q.pt 1

/-- **The `Y` step** (Gonthier's `ecpY`): `ecpN (ecpU x₀)`. -/
@[reducible] noncomputable def ecpY : PointedMap := (G.ecpUMap x₀).ecpN icpX

/-- **The `H` step** (Gonthier's `ecpH`): `ecpN (ecpY x₀)`. -/
@[reducible] noncomputable def ecpH : PointedMap := (G.ecpY x₀).map.ecpN (G.ecpY x₀).pt

/-- The injection of `G` into the `Y` map (Gonthier's `icpY`): `icpN ∘ icpU`. -/
@[reducible] def icpY : G.Dart → (G.ecpY x₀).map.Dart := fun x => icp (icp x)

/-- The injection of `G` into the `H` map (Gonthier's `icpH`): `icpN ∘ icpY`. -/
@[reducible] def icpH : G.Dart → (G.ecpH x₀).map.Dart := fun x => icp (icp (icp x))

/-- The injection of `G` into the `K` map (Gonthier's `icpK`). -/
@[reducible] def icpK : G.Dart → (G.ecpK x₀).map.Dart := icp

end Hypermap

/-- The base map of construction programs (Gonthier's `cpmap0`): two darts (`Bool`), `edge` and
`node` both `not`, `face` the identity. -/
@[reducible] def cpmap0 : Hypermap where
  Dart := Bool
  edge := not
  node := not
  face := id
  node_face_edge x := by cases x <;> rfl

/-- **The map of a construction program** (Gonthier's `cpmap`): the program run right to left
from `cpmap0` pointed at `true`, one hypermap construction per step. -/
noncomputable def cpmap : Cprog → PointedMap
  | [] => ⟨cpmap0, true⟩
  | .r n :: cp => (cpmap cp).map.ecpR (cpmap cp).pt n
  | .r' :: cp => (cpmap cp).map.ecpR' (cpmap cp).pt
  | .y :: cp => (cpmap cp).map.ecpY (cpmap cp).pt
  | .h :: cp => (cpmap cp).map.ecpH (cpmap cp).pt
  | .u :: cp => (cpmap cp).map.ecpU (cpmap cp).pt
  | .k :: cp => (cpmap cp).map.ecpK (cpmap cp).pt
  | .a :: cp => (cpmap cp).map.ecpA (cpmap cp).pt

/-- **The map of a configuration** (Gonthier's `cfmap`): `cpmap cf.prog`. -/
noncomputable def cfmap (cf : Config) : PointedMap := cpmap cf.prog

/-- **The ring of a configuration** (Gonthier's `cfring`): `reverse (cpring (cfmap cf))`. -/
noncomputable def cfring (cf : Config) : List (cfmap cf).map.Dart :=
  ((cfmap cf).map.cpring (cfmap cf).pt).reverse

/-- **The kernel transversal** (Gonthier's `cpker`): for a configuration program, one dart for
each face of `cpmap cp` not incident to its ring: nothing for the base map, the injected list for
`R` and `Y` steps, and for an `H` step the injected second ring dart followed by the injected
kernel of the previous map. -/
noncomputable def cpker : (cp : Cprog) → List (cpmap cp).map.Dart
  | .r _ :: cp => cpker cp
  | .y :: cp => (cpker cp).map ((cpmap cp).map.icpY (cpmap cp).pt)
  | .h :: cp =>
    match (cpmap cp).map.cpring (cpmap cp).pt with
    | _ :: x :: _ => (x :: cpker cp).map ((cpmap cp).map.icpH (cpmap cp).pt)
    | _ => []
  | _ => []

end MetaMathlibExt.FourColor
