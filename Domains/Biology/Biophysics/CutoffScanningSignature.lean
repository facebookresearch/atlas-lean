/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import MathlibExt.Topology.TDA.RipsCech

/-!
# Cutoff-scanning distance signature of a mutation site

The wild-type coordinates determine the contact graphs. Each edge contributes once, to the
unordered pair of its endpoint labels. The second block of the signature is the signed change in
side-chain pharmacophore counts; it requires no mutant coordinates. The two blocks may use the
same alphabet, or a coarser classification for the distance scan. A finite scan summarizes the
distance matrix; it need not determine the individual distances.

Source: D. E. V. Pires, D. B. Ascher and T. L. Blundell, “mCSM: predicting the effects of
mutations in proteins using graph-based signatures”, *Bioinformatics* 30 (2014), 335–342,
§2.1 and Algorithm 1, <https://doi.org/10.1093/bioinformatics/btt691> (PMC3904523).
-/

@[expose] public section

namespace Domains.Biology.Biophysics.CutoffScanningSignature

/-- Ignoring atom character gives the single-class scan. -/
def singleClass {A : Type*} (_ : A) : Unit := ()

/-- The two labels of the polar versus hydrophobic scan. -/
inductive Polarity | polar | hydrophobic
  deriving DecidableEq

instance : Fintype Polarity where
  elems := {.polar, .hydrophobic}
  complete x := by cases x <;> simp

/-- The eight atom categories of the pharmacophore classification. -/
inductive Pharmacophore
  | hydrophobic | positive | negative | hydrogenAcceptor | hydrogenDonor | aromatic | sulphur
  | neutral
  deriving DecidableEq

instance : Fintype Pharmacophore where
  elems := {.hydrophobic, .positive, .negative, .hydrogenAcceptor, .hydrogenDonor, .aromatic,
    .sulphur, .neutral}
  complete x := by cases x <;> simp

/-- Wild-type atoms in the closed ball about the centroid of the nonempty residue.
The subtype of this finset is the vertex type for the contact graph. -/
noncomputable def environment {A : Type*} [Fintype A] (pos : A → EuclideanSpace ℝ (Fin 3))
    (residue : {s : Finset A // s.Nonempty}) (ρ : ℝ) : Finset A :=
  Finset.univ.filter fun a ↦ dist (pos a) (residue.val.centroid ℝ pos) ≤ ρ

/-- Membership includes atoms on the radius boundary. -/
@[simp] theorem mem_environment {A : Type*} [Fintype A] (pos : A → EuclideanSpace ℝ (Fin 3))
    (residue : {s : Finset A // s.Nonempty}) (ρ : ℝ) (a : A) :
    a ∈ environment pos residue ρ ↔ dist (pos a) (residue.val.centroid ℝ pos) ≤ ρ := by
  simp [environment]

/-- Rigidly moving the whole protein preserves the selected atom identities, since an affine
isometry takes the equal-weight centroid of a nonempty residue to the new centroid. -/
theorem environment_affineIsometry {A : Type*} [Fintype A] (pos : A → EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
    (residue : {s : Finset A // s.Nonempty}) (ρ : ℝ) :
    environment (f ∘ pos) residue ρ = environment pos residue ρ := by
  have hc : f (residue.val.centroid ℝ pos) = residue.val.centroid ℝ (f ∘ pos) :=
    residue.val.map_affineCombination pos _
      (residue.val.sum_centroidWeights_eq_one_of_nonempty ℝ residue.property) f.toAffineMap
  ext a
  simp only [mem_environment, ← hc, Function.comp_apply, f.isometry.dist_eq]

variable {A L X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The Rips graph of the pseudometric on atom identities induced by their positions. Distinct
atoms at the same point remain distinct vertices. -/
def contactGraph (pos : A → X) (δ : ℝ) : SimpleGraph A :=
  @MathlibExt.Topology.TDA.ripsGraph A (PseudoMetricSpace.induced pos inferInstance) δ

/-- The cutoff is inclusive even if two distinct atom identities occupy the same point. -/
@[simp] theorem contactGraph_adj (pos : A → X) (δ : ℝ) (x y : A) :
    (contactGraph pos δ).Adj x y ↔ x ≠ y ∧ dist (pos x) (pos y) ≤ δ := Iff.rfl

noncomputable instance (pos : A → X) (δ : ℝ) [DecidableEq A] :
    DecidableRel (contactGraph pos δ).Adj := fun x y ↦
  inferInstanceAs (Decidable (x ≠ y ∧ dist (pos x) (pos y) ≤ δ))

/-- An isometry does not change a contact graph on fixed atom identities. -/
theorem contactGraph_isometry (pos : A → X) {f : X → Y} (hf : Isometry f) (δ : ℝ) :
    contactGraph (f ∘ pos) δ = contactGraph pos δ := by
  ext x y
  simp [hf.dist_eq]

variable [Fintype A] [DecidableEq A] [DecidableEq L]

/-- Cumulative distance count in the bin `p`: each graph edge is one unordered pair of *atoms*,
whose image under the atom labelling is one unordered pair of *classes*. Diagonal class bins may
therefore contain edges, but graph loops never occur. -/
noncomputable def classPairCount (pos : A → X) (label : A → L) (δ : ℝ) (p : Sym2 L) : ℕ :=
  ((contactGraph pos δ).edgeFinset.filter fun e ↦ e.map label = p).card

/-- Exchanging the two labels addresses exactly the same bin. -/
theorem classPairCount_swap (pos : A → X) (label : A → L) (δ : ℝ) (u v : L) :
    classPairCount pos label δ s(u, v) = classPairCount pos label δ s(v, u) :=
  congrArg (classPairCount pos label δ) Sym2.eq_swap

/-- As the cutoff increases, contacts can enter a bin but never leave it. -/
theorem classPairCount_mono (pos : A → X) (label : A → L) (p : Sym2 L) :
    Monotone (fun δ ↦ classPairCount pos label δ p) := by
  intro δ₁ δ₂ h
  apply Finset.card_le_card <| Finset.filter_subset_filter _ <| SimpleGraph.edgeFinset_mono ?_
  exact fun _ _ hxy ↦ ⟨hxy.1, hxy.2.trans h⟩

/-- The class-pair bins partition the graph edges, including edges with equal endpoint labels. -/
theorem sum_classPairCount [Fintype L] (pos : A → X) (label : A → L) (δ : ℝ) :
    ∑ p : Sym2 L, classPairCount pos label δ p = (contactGraph pos δ).edgeFinset.card := by
  simpa [classPairCount] using Finset.sum_card_fiberwise_eq_card_filter
    (contactGraph pos δ).edgeFinset Finset.univ (Sym2.map label)

/-- No bin can exceed its count in the complete graph on the same atoms. -/
theorem classPairCount_le_saturated (pos : A → X) (label : A → L) (δ : ℝ) (p : Sym2 L) :
    classPairCount pos label δ p ≤
      ((⊤ : SimpleGraph A).edgeFinset.filter fun e ↦ e.map label = p).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ (SimpleGraph.edgeFinset_mono le_top))

/-- Once the cutoff reaches every interatomic distance, each bin attains its bound. -/
theorem classPairCount_eq_saturated (pos : A → X) (label : A → L) (δ : ℝ) (p : Sym2 L)
    (h : ∀ x y, x ≠ y → dist (pos x) (pos y) ≤ δ) :
    classPairCount pos label δ p =
      ((⊤ : SimpleGraph A).edgeFinset.filter fun e ↦ e.map label = p).card := by
  have hg : contactGraph pos δ = ⊤ := by
    ext x y
    exact ⟨And.left, fun hxy ↦ ⟨hxy, h x y hxy⟩⟩
  unfold classPairCount
  rw [SimpleGraph.edgeFinset_inj.mpr hg]

/-- In a radius-`ρ` site, the cutoff `2 * ρ` already counts every unordered distinct pair. -/
theorem environment_saturated {B : Type*} [Fintype B] [DecidableEq B]
    (pos : B → EuclideanSpace ℝ (Fin 3)) (residue : {s : Finset B // s.Nonempty}) (ρ : ℝ)
    (label : B → L) (p : Sym2 L) :
    let atoms := environment pos residue ρ
    classPairCount (fun a : atoms ↦ pos a) (fun a ↦ label a) (2 * ρ) p =
      ((⊤ : SimpleGraph atoms).edgeFinset.filter fun e ↦ e.map (fun a ↦ label a.val) = p).card := by
  dsimp only
  apply classPairCount_eq_saturated
  intro x y _
  rw [two_mul]
  exact (dist_triangle_right _ _ (residue.val.centroid ℝ pos)).trans
    (add_le_add ((mem_environment ..).mp x.property) ((mem_environment ..).mp y.property))

/-- Rigid motions and, more generally, distance-preserving maps leave every bin unchanged. -/
theorem classPairCount_isometry (pos : A → X) (label : A → L) {f : X → Y} (hf : Isometry f)
    (δ : ℝ) (p : Sym2 L) : classPairCount (f ∘ pos) label δ p = classPairCount pos label δ p := by
  unfold classPairCount
  rw [SimpleGraph.edgeFinset_inj.mpr (contactGraph_isometry pos hf δ)]

/-- Side-chain atom multiplicities. The input is a finset of atom identities, not of positions. -/
def sideChainCounts {B P : Type*} [DecidableEq P] (sideChain : Finset B) (label : B → P)
    (p : P) : ℕ := (sideChain.filter fun a ↦ label a = p).card

/-- Mutant minus wild type, computed after conversion to integers so that losses are negative. -/
def pharmacophoreChange {P : Type*} (wt mt : P → ℕ) (p : P) : ℤ := (mt p : ℤ) - wt p

/-- A uniform positive cutoff scan. `K` is the number of sampled cutoffs (not intervals).
For a nonempty scan the upper endpoint is the *last sampled* cutoff. -/
structure CutoffGrid (K : ℕ) where
  /-- First cutoff. -/
  min : ℝ
  /-- Distance increment between successive cutoffs. -/
  step : ℝ
  min_pos : 0 < min
  step_pos : 0 < step

/-- The cutoff at zero-based index `k`. -/
def CutoffGrid.cutoff {K : ℕ} (g : CutoffGrid K) (k : Fin K) : ℝ := g.min + k.val * g.step

/-- When there are `n + 1` samples, the inclusive upper cutoff is `min + n * step`. -/
@[simp] theorem CutoffGrid.cutoff_last {n : ℕ} (g : CutoffGrid (n + 1)) :
    g.cutoff (Fin.last n) = g.min + n * g.step := rfl

/-- A positive step visits the cutoffs in strictly increasing order. -/
theorem CutoffGrid.strictMono_cutoff {K : ℕ} (g : CutoffGrid K) : StrictMono g.cutoff := by
  intro i j hij
  exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) g.step_pos) _

/-- Coordinates of the fixed-length structural descriptor: one bin per cutoff and unordered
scan-class pair, followed by one signed count difference per side-chain class. -/
abbrev SignatureIndex (K : ℕ) (L P : Type*) := (Fin K × Sym2 L) ⊕ P

/-- Concatenate the cumulative histograms of the wild-type site and the pharmacophore change. -/
noncomputable def signature {K : ℕ} {P : Type*} (g : CutoffGrid K) (pos : A → X) (label : A → L)
    (wt mt : P → ℕ) : SignatureIndex K L P → ℤ :=
  Sum.elim (fun kp ↦ (classPairCount pos label (g.cutoff kp.1) kp.2 : ℤ))
    (pharmacophoreChange wt mt)

/-- Exact number of structural coordinates. Taking `P = L` gives the common-alphabet formula;
the eight-class change block can also be retained for a binary or single-class scan. -/
theorem card_signatureIndex (K : ℕ) (L P : Type*) [Fintype L] [Fintype P] :
    Fintype.card (SignatureIndex K L P) =
      K * (Fintype.card L * (Fintype.card L + 1) / 2) + Fintype.card P := by
  simp [SignatureIndex, Sym2.card, Nat.choose_two_right, Nat.mul_comm (Fintype.card L + 1)]

/-- An isometry leaves the entire structural signature unchanged, not just its total counts. -/
theorem signature_isometry {K : ℕ} {P : Type*} (g : CutoffGrid K) (pos : A → X) (label : A → L)
    (wt mt : P → ℕ) {f : X → Y} (hf : Isometry f) :
    signature g (f ∘ pos) label wt mt = signature g pos label wt mt := by
  funext i
  cases i with
  | inl kp => exact congrArg Int.ofNat (classPairCount_isometry pos label hf _ _)
  | inr p => rfl

/-- Select the wild-type environment and concatenate its contact counts with the change in
side-chain counts, over finite alphabets. The wild-type side chain is a subset of the selected
residue, not the surrounding site. The mutant side chain needs labels but no coordinates. The
result is an integer vector of finite support on the full structural coordinate type. -/
noncomputable def siteSignature {K : ℕ} {B P : Type*} [Fintype L] [Fintype P] [DecidableEq P]
    (g : CutoffGrid K) (pos : A → EuclideanSpace ℝ (Fin 3))
    (residue : {s : Finset A // s.Nonempty}) (ρ : ℝ) (label : A → L)
    (wtSideChain : {s : Finset A // s ⊆ residue.val}) (mutSideChain : Finset B)
    (wtLabel : A → P) (mutLabel : B → P) : SignatureIndex K L P →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm <|
    signature g (fun a : environment pos residue ρ ↦ pos a) (fun a ↦ label a)
      (sideChainCounts wtSideChain.val wtLabel) (sideChainCounts mutSideChain mutLabel)

/-- Rigid motion of the input structure preserves the end-to-end signature, including selection
of the environment around the recomputed geometric centre. -/
theorem siteSignature_affineIsometry {K : ℕ} {B P : Type*} [Fintype L] [Fintype P] [DecidableEq P]
    (g : CutoffGrid K) (pos : A → EuclideanSpace ℝ (Fin 3))
    (residue : {s : Finset A // s.Nonempty}) (ρ : ℝ) (label : A → L)
    (wtSideChain : {s : Finset A // s ⊆ residue.val}) (mutSideChain : Finset B)
    (wtLabel : A → P) (mutLabel : B → P)
    (f : EuclideanSpace ℝ (Fin 3) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    siteSignature g (f ∘ pos) residue ρ label wtSideChain mutSideChain wtLabel mutLabel =
      siteSignature g pos residue ρ label wtSideChain mutSideChain wtLabel mutLabel := by
  unfold siteSignature
  rw [environment_affineIsometry pos f residue ρ]
  exact congrArg Finsupp.equivFunOnFinite.symm
    (signature_isometry g (fun a : environment pos residue ρ ↦ pos a) _ _ _ f.isometry)

/-- Optional experimental conditions and relative solvent accessibility, distinct from the
fixed-length structural coordinates. -/
inductive Measurement | pH | temperature | relativeSolventAccessibility
  deriving DecidableEq

instance : Fintype Measurement where
  elems := {.pH, .temperature, .relativeSolventAccessibility}
  complete x := by cases x <;> simp

/-- Append exactly the available measurements, without treating a missing value as zero.
The signed structural coordinates embed in `ℝ` so the new coordinates can be real-valued. -/
def appendMeasurements {I : Type*} (v : I → ℤ) (available : Finset Measurement)
    (value : available → ℝ) : I ⊕ ↥available → ℝ := Sum.elim (fun i ↦ (v i : ℝ)) value

/-- The augmented signature has one extra coordinate for each supplied measurement. -/
theorem card_withMeasurements (K : ℕ) (L P : Type*) [Fintype L] [Fintype P]
    (available : Finset Measurement) :
    Fintype.card (SignatureIndex K L P ⊕ ↥available) =
      K * (Fintype.card L * (Fintype.card L + 1) / 2) + Fintype.card P + available.card := by
  rw [Fintype.card_sum, card_signatureIndex, Fintype.card_coe]

end Domains.Biology.Biophysics.CutoffScanningSignature
