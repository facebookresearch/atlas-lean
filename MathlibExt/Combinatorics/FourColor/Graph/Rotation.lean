/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourColor.Graph.Euler
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Dart

/-!
# Rotation systems and the hypermap of an embedded graph

A rotation system of a simple graph `G` is a permutation `rot` of the darts (arcs) of `G` that
fixes the tail of every dart and permutes the darts leaving each vertex cyclically. It determines
a hypermap whose darts are the arcs of `G`, with `edge` the reversal of an arc, `node` the
rotation and `face` determined by `node (face (edge x)) = x`.

Its dual hypermap has the vertices of `G` as faces, so a face coloring of the dual is a proper
vertex coloring of `G`; and the dual is bridgeless because a simple graph has no loops. Hence
the four color theorem for planar bridgeless hypermaps colors every graph with a planar rotation
system (`RotationSystem.colorable_of_planar`).
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- **Rotation system.** A rotation system of a simple graph $G$ is a permutation $\rho$ of the
darts of $G$ such that $\rho(d)$ has the same tail as $d$ for every dart $d$, and any two darts
with the same tail lie in the same cycle of $\rho$. -/
structure RotationSystem (G : SimpleGraph V) where
  /-- The rotation of the darts around their common tail. -/
  rot : Equiv.Perm G.Dart
  /-- The rotation keeps tails: $\rho(d)$ has the tail of $d$. -/
  fst_rot : ∀ d, (rot d).fst = d.fst
  /-- Darts with a common tail lie in one cycle of the rotation. -/
  sameCycle : ∀ d d', d.fst = d'.fst → rot.SameCycle d d'

/-- The reversal of darts $d \mapsto \bar d$ as a permutation of the darts of $G$. -/
def dartSymm (G : SimpleGraph V) : Equiv.Perm G.Dart :=
  Function.Involutive.toPerm Dart.symm Dart.symm_involutive

/-- The reversal permutation sends $d$ to $\bar d$. -/
@[simp] theorem dartSymm_apply (d : G.Dart) : dartSymm G d = d.symm := rfl

namespace RotationSystem

variable (R : RotationSystem G)

/-- The inverse rotation keeps tails: $\rho^{-1}(d)$ has the tail of $d$. -/
theorem fst_rot_symm (d : G.Dart) : (R.rot.symm d).fst = d.fst := by
  conv_rhs => rw [← R.rot.apply_symm_apply d]
  rw [R.fst_rot]

/-- Powers of the rotation keep tails: $\rho^n(d)$ has the tail of $d$. -/
theorem fst_rot_pow (n : ℕ) (d : G.Dart) : ((R.rot ^ n) d).fst = d.fst := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, R.fst_rot, ih]

/-- Integer powers of the rotation keep tails: $\rho^i(d)$ has the tail of $d$. -/
theorem fst_rot_zpow (i : ℤ) (d : G.Dart) : ((R.rot ^ i) d).fst = d.fst := by
  induction i using Int.induction_on generalizing d with
  | zero => rfl
  | succ n ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih]; exact R.fst_rot d
  | pred n ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]; exact R.fst_rot_symm d

/-- Darts in one cycle of the rotation have the same tail. -/
theorem fst_eq_of_sameCycle {d d' : G.Dart} (h : R.rot.SameCycle d d') : d.fst = d'.fst := by
  obtain ⟨i, rfl⟩ := h
  exact (R.fst_rot_zpow i d).symm

/-- **The hypermap of a rotation system.** Its darts are the darts of $G$, `edge` reverses a
dart, `node` is the rotation $\rho$, and `face d` $= \rho^{-1}(\bar d)$, where $\bar d$ is the
reversal of $d$. -/
def toHypermap [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : Hypermap :=
  Hypermap.ofPerms (dartSymm G) R.rot

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The edge function of the hypermap of a rotation system is reversal: $e(d) = \bar d$. -/
theorem toHypermap_edge (d : G.Dart) : R.toHypermap.edge d = d.symm := rfl

/-- The node function of the hypermap of a rotation system is the rotation: $n(d) = \rho(d)$. -/
theorem toHypermap_node (d : G.Dart) : R.toHypermap.node d = R.rot d := rfl

/-- The face function of the hypermap of a rotation system: $f(d) = \rho^{-1}(\bar d)$. -/
theorem toHypermap_face (d : G.Dart) : R.toHypermap.face d = R.rot.symm d.symm := rfl

/-- The node permutation of the hypermap of a rotation system is $\rho$. -/
theorem toHypermap_nodePerm : R.toHypermap.nodePerm = R.rot := by
  ext d
  rfl

/-- The hypermap of a rotation system is loopless: reversing a dart changes its tail. -/
theorem loopless_toHypermap : R.toHypermap.Loopless := by
  intro d hd
  have hd' : R.rot.SameCycle d d.symm := by
    have : R.toHypermap.nodePerm.SameCycle d (R.toHypermap.edge d) := hd
    rwa [toHypermap_nodePerm] at this
  exact d.fst_ne_snd (R.fst_eq_of_sameCycle hd')

/-- **Face colorings of the dual are vertex colorings.** If the dual of the hypermap of a
rotation system of $G$ is four-colorable, then $G$ is $4$-colorable. -/
theorem colorable_of_fourColorable_dual (h : R.toHypermap.dual.FourColorable) :
    G.Colorable 4 := by
  classical
  obtain ⟨k, hedge, hface⟩ := h
  -- `k` is constant on rotation orbits
  have hrot : ∀ d, k (R.rot.symm d) = k d := by
    intro d
    have h := hface d
    rwa [show R.toHypermap.dual.face d = R.rot.symm d from
      (Hypermap.dual_face R.toHypermap d).trans rfl] at h
  have hpow : ∀ (n : ℕ) d, k ((R.rot ^ n) d) = k d := by
    intro n
    induction n with
    | zero => intro d; rfl
    | succ n ih =>
      intro d
      rw [pow_succ', Equiv.Perm.mul_apply, ← ih d]
      conv_rhs => rw [← R.rot.symm_apply_apply ((R.rot ^ n) d)]
      exact (hrot _).symm
  have hconst : ∀ d d' : G.Dart, d.fst = d'.fst → k d = k d' := by
    intro d d' h
    obtain ⟨n, rfl⟩ := (R.sameCycle d d' h).exists_nat_pow_eq
    exact (hpow n d).symm
  let col : V → Fin 4 := fun v =>
    if hv : ∃ d : G.Dart, d.fst = v then k hv.choose else 0
  have hcol : ∀ d : G.Dart, col d.fst = k d := by
    intro d
    have hv : ∃ d' : G.Dart, d'.fst = d.fst := ⟨d, rfl⟩
    simp only [col, dite_eq_left hv]
    exact hconst _ _ hv.choose_spec
  refine ⟨Coloring.mk col fun {u v} huv => ?_⟩
  let d : G.Dart := ⟨(u, v), huv⟩
  have h1 : col u = k d := hcol d
  have h2 : col v = k d.symm := hcol d.symm
  rw [h1, h2]
  have he : R.toHypermap.dual.edge d = d.symm :=
    (Hypermap.dual_edge R.toHypermap d).trans
      (Equiv.apply_symm_apply R.rot d.symm)
  have := hedge d
  rw [he] at this
  exact this.symm

/-- **Graphs with a planar rotation system are 4-colorable**, given the four color theorem for
planar bridgeless hypermaps. -/
theorem colorable_of_planar
    (h : ∀ M : Hypermap, M.Planar → M.Bridgeless → M.FourColorable)
    (hp : R.toHypermap.Planar) : G.Colorable 4 :=
  R.colorable_of_fourColorable_dual
    (h _ ((Hypermap.planar_dual _).mpr hp) ((Hypermap.bridgeless_dual _).mpr R.loopless_toHypermap))

end RotationSystem

end MetaMathlibExt.FourColor
