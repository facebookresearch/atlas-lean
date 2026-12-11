/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Trace reconstruction on a regular tree with indels

Each original site can contribute zero, one or two bits to the next generation. Deleting
its original bit does not suppress insertion on its right. A child sequence is generated
once and is the common parent of all the traces below that child.

The probability kernels extend to the endpoints of the unit interval and to all arities;
the reconstruction problem of Andoni, Daskalakis, Hassidim and Roch uses positive mutation
rates and an odd arity. The known length of the uniform root is not an alignment of the leaves.
-/

@[expose] public section

namespace Phylogenetics.TreeTrace

open MeasureTheory ProbabilityTheory
open scoped unitInterval ENNReal

private noncomputable def coin (p : I) : PMF Bool := (bernoulliMeasure true false p).toPMF

/-- **One-edge sequence channel.**
For a finite binary word and substitution, deletion and insertion probabilities `s, δ, ι` in
`[0,1]`, independently at each old site delete its bit with probability `δ`, otherwise flip it
with probability `s`; independently insert a fair bit on its right with probability `ι`, even
when the old bit was deleted. Concatenate the emissions in the original site order. Coins whose
outcome is unobserved are integrated out. Definition 1.1 uses positive rates.
Sources: Andoni, Daskalakis, Hassidim and Roch, *Global Alignment of Molecular Sequences via
Ancestral State Reconstruction*, arXiv:0912.2577v1, Definition 1.1. -/
noncomputable def edgeLaw (s δ ι : I) : List Bool → PMF (List Bool)
  | [] => PMF.pure []
  | x :: xs =>
    let rest : PMF (List Bool) := edgeLaw s δ ι xs
    let tailLaw : PMF (List Bool) := (coin ι).bind fun ins =>
      if ins then (PMF.uniformFintype Bool).bind fun b => rest.map (b :: ·) else rest
    (coin δ).bind fun del =>
      if del then tailLaw else (coin s).bind fun f => tailLaw.map ((x ^^ f) :: ·)

private theorem cons_nil_mass (p : PMF (List Bool)) (b : Bool) :
    (p.map (b :: ·)) [] = 0 := by simp [PMF.map_apply]

/-- **Probability of a completely empty trace.**
For any finite parent word `x` and rates `s, δ, ι ∈ [0,1]`, the mass of the empty word after
one edge is `[δ(1 − ι)] ^ x.length`. Every original bit must be deleted and none of its sites
may insert. This includes the empty parent, whose empty trace has probability one.
Sources: Derived here from Andoni, Daskalakis, Hassidim and Roch, arXiv:0912.2577v1,
Definition 1.1 (independent deletion and insertion). -/
theorem edgeLaw_empty_mass (s δ ι : I) (x : List Bool) :
    edgeLaw s δ ι x [] =
      ((unitInterval.toNNReal δ : ℝ≥0∞) * unitInterval.toNNReal (unitInterval.symm ι)) ^
        x.length := by
  classical
  induction x with
  | nil => simp [edgeLaw]
  | cons b xs ih =>
    simp only [edgeLaw, PMF.bind_apply, tsum_fintype, Fintype.sum_bool, Bool.false_eq_true,
      ↓reduceIte, cons_nil_mass, mul_zero, add_zero, zero_add, List.length_cons, ih, pow_succ]
    simp [coin, Measure.toPMF_apply, bernoulliMeasure_apply, mul_comm, mul_left_comm]

private theorem coin_symm (s : I) : coin (unitInterval.symm s) = (coin s).map Bool.not := by
  classical
  apply PMF.ext
  intro b
  cases b <;> simp [coin, PMF.map_apply, tsum_fintype, Fintype.sum_bool,
    Measure.toPMF_apply, bernoulliMeasure_apply]

/-- **Complementary substitution rates.**
For every binary parent word `x` and `s, δ, ι ∈ [0,1]`, complementing all parent bits and
replacing the flip probability `s` by `1 − s` gives exactly the same one-edge law, without
changing deletion or insertion. Thus a one-edge observation alone does not fix the sign of the
substitution correlation if both the parental orientation and the flip rate are unknown.
Sources: Derived here from Andoni, Daskalakis, Hassidim and Roch, arXiv:0912.2577v1,
Definition 1.1. -/
theorem edgeLaw_complement (s δ ι : I) (x : List Bool) :
    edgeLaw (unitInterval.symm s) δ ι (x.map Bool.not) = edgeLaw s δ ι x := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.map_cons, edgeLaw, ih, coin_symm, PMF.bind_map, Function.comp_def,
      Bool.not_xor_not]

/-- **Unaligned leaves conditional on the root.**
For rates `s, δ, ι ∈ [0,1]`, natural arity `d`, height `H` and fixed binary root `x`, the law
on the `d^H` leaf words is the point mass at `x` for height zero. At positive height it samples
an independent one-edge child and its subtree for each of the `d` branches. Leaves are labelled
in child-major order; shared paths are sampled once. The construction includes the odd arities
and positive rates of the source, and reveals neither internal words nor positional homologies.
Sources: Andoni, Daskalakis, Hassidim and Roch, arXiv:0912.2577v1, Definition 1.1 and §1.2. -/
noncomputable def leafLaw (s δ ι : I) (d : ℕ) :
    (H : ℕ) → List Bool → PMF (Fin (d ^ H) → List Bool)
  | 0, x => PMF.pure fun _ => x
  | H + 1, x =>
    let child := (edgeLaw s δ ι x).bind (leafLaw s δ ι d H)
    (Vector.ofFnM (n := d) fun _ => child).map fun children j =>
      let ij : Fin d × Fin (d ^ H) := finProdFinEquiv.symm (j.cast Nat.pow_succ')
      children[ij.1] ij.2

/-- **Joint law of the uniform root and its unaligned leaf words.**
For natural `k, d, H` and rates `s, δ, ι ∈ [0,1]`, give each of the `2^k` root words equal
mass, then sample its `d^H` labelled leaves by the regular tree channel. The first component is
the hidden truth for scoring; only the second component is an observation. The source takes
`d` odd and all three rates positive.
Sources: Andoni, Daskalakis, Hassidim and Roch, arXiv:0912.2577v1, Definition 1.1 and the
setup of Theorem 1.3. -/
noncomputable def rootLeafLaw (s δ ι : I) (d H k : ℕ) :
    PMF ((Fin k → Bool) × (Fin (d ^ H) → List Bool)) :=
  (PMF.uniformFintype (Fin k → Bool)).bind fun x =>
    (leafLaw s δ ι d H (List.ofFn x)).map (Prod.mk x)

/-- **Root marginal.**
For all natural `d, H, k` and mutation rates `s, δ, ι ∈ [0,1]`, forgetting the leaf observations
in the joint experiment gives the uniform distribution on length-`k` binary words.
Sources: Derived here from Andoni, Daskalakis, Hassidim and Roch, arXiv:0912.2577v1,
Definition 1.1. -/
theorem rootLeafLaw_root (s δ ι : I) (d H k : ℕ) :
    (rootLeafLaw s δ ι d H k).map Prod.fst = PMF.uniformFintype (Fin k → Bool) := by
  unfold rootLeafLaw
  rw [PMF.map_bind]
  have hx (x : Fin k → Bool) :
      ((leafLaw s δ ι d H (List.ofFn x)).map (Prod.mk x)).map Prod.fst = PMF.pure x := by
    rw [PMF.map_comp]
    exact PMF.map_const _ _
  simp only [hx, PMF.bind_pure]

end Phylogenetics.TreeTrace
