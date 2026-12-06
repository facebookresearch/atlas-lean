/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.CutoffScanningSignature

/-! # Cutoff-scanning distance signature of a mutation site -/

@[expose] public section

namespace WantedExt.Biology.CutoffScanningSignatureWanted

open Domains.Biology.Biophysics.CutoffScanningSignature

/-- The mutation signature concatenates distance counts by unordered class pair, signed
mutant-minus-wild-type side-chain counts, and the available pH, temperature and relative
solvent accessibility measurements. It is a feature vector for supervised regression or
classification of changes in folding free energy or binding affinity.

The protein has finitely many wild-type atoms in Euclidean three-space and a nonempty
wild-type residue. Its environment includes atoms at distance `≤ ρ` from the residue's
equal-weight geometric centre. At each positive cutoff, `contactGraph` joins distinct
atoms at distance at most that cutoff; `classPairCount` counts each unordered edge once,
including edges whose labels coincide. These counts are cumulative, without normalization.
The grid has `n + 1` samples, positive minimum and step, and final sample `Dmax`.

The supplied `wtSideChain ⊆ residue` and `mutSideChain` are the side-chain atom sets;
`residueCounts` counts their labels and subtraction takes place in the integers before
embedding in the real feature vector. Missing measurements have no coordinate. The finite
class type `L` can be `Unit` with `singleClass`, `Polarity`, or `Pharmacophore`, the source's
single-class, polar/hydrophobic and eight-class classifications, respectively.

Source: D. E. Pires, D. B. Ascher and T. L. Blundell, "mCSM: predicting the effects of
mutations in proteins using graph-based signatures", Bioinformatics 30 (2014), 335–342,
Section 2.1 and Algorithm 1, https://doi.org/10.1093/bioinformatics/btt691 (PMC3904523).
The side-chain restriction follows the stated construction; the same imported counting
formula also permits whole-residue counts. -/
public def_wanted cutoffScanningSignature {A B L : Type*}
    [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L]
    (pos : A → EuclideanSpace ℝ (Fin 3))
    (residue : {s : Finset A // s.Nonempty}) (ρ : ℝ) (label : A → L)
    (wtSideChain : {s : Finset A // s ⊆ residue.val}) (mutSideChain : Finset B)
    (mutLabel : B → L) (n : ℕ) (g : CutoffGrid (n + 1)) (Dmax : ℝ)
    (hmax : g.cutoff (Fin.last n) = Dmax)
    (available : Finset Measurement) (value : available → ℝ) :
    let atoms := environment pos residue ρ
    {v : SignatureIndex (n + 1) L L ⊕ ↥available → ℝ //
      (∀ (k : Fin (n + 1)) (q : Sym2 L),
        v (Sum.inl (Sum.inl (k, q))) =
          (classPairCount (fun a : atoms ↦ pos a) (fun a ↦ label a) (g.cutoff k) q : ℝ)) ∧
      (∀ p : L, v (Sum.inl (Sum.inr p)) =
        (pharmacophoreChange (residueCounts wtSideChain.val label)
          (residueCounts mutSideChain mutLabel) p : ℝ)) ∧
      (∀ m : available, v (Sum.inr m) = value m) ∧
      (∀ q : Sym2 L,
        Monotone (fun δ ↦ classPairCount (fun a : atoms ↦ pos a) (fun a ↦ label a) δ q))}

end WantedExt.Biology.CutoffScanningSignatureWanted
