/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# Neural codes and their realizations

A neural code on `n` neurons is any family of subsets of `Fin n`, represented as a set of finsets.
A codeword is maximal when it is maximal for inclusion within the code; this is Mathlib's
`Maximal (· ∈ C) σ` for a code `C` and a word `σ`. A family of subsets of a Euclidean stimulus
space realizes the code if its nonempty regions give exactly the codewords: the region of `σ`
consists of the stimuli lying in exactly the sets indexed by `σ`. In particular, the region of the
empty word is the part of the stimulus space outside all the sets. Every code has an open
realization in every positive dimension, by taking a disjoint open region for each word.

## References

* Aaron Chen, Florian Frick and Anne Shiu, *Neural Codes, Decidability, and a New Local Obstruction
  to Convexity*, SIAM Journal on Applied Algebra and Geometry 3 (2019), no. 1, 44–66,
  [doi:10.1137/18M1186563](https://doi.org/10.1137/18M1186563), Definition 2.1 and equation (2.1),
  Remark 2.2 and the sentence following it (p. 46), and Remark 2.19 (codes and the empty set).
* Carina Curto, Vladimir Itskov, Alan Veliz-Cuba and Nora Youngs,
  *The Neural Ring: An Algebraic Tool for Analyzing the Intrinsic Structure of Neural Codes*,
  Bulletin of Mathematical Biology 75 (2013), no. 9, 1571–1611, Lemma 2.1 (p. 1576).
  The open realization below uses their disjoint neighborhoods construction with open intervals
  in the first coordinate.
-/

public section

open Set

/-- **Neural code.** A neural code on `n` neurons is an arbitrary set of finite subsets of the
`n` labels `Fin n`. Its members are codewords. The maximal codewords are `Maximal (· ∈ C) σ`:
`σ ∈ C` and no codeword strictly contains `σ`. There is no downward-closure or nonemptiness
condition. Since the type of codewords is finite, the code can be listed as a finset.
See Chen, Frick and Shiu, Definition 2.1(1), p. 46. -/
abbrev MathlibExt.Combinatorics.NeuralCode (n : ℕ) := Set (Finset (Fin n))

namespace MathlibExt.Combinatorics.NeuralCode

variable {n d : ℕ}

/-- **Realization of a neural code.** For a stimulus space `X ⊆ ℝ^d` and sets `U i ⊆ X`, the family
`U` realizes `C` if for every `σ ⊆ Fin n`, `σ ∈ C` exactly when the region
$(\bigcap_{i\in\sigma} U_i)\setminus (\bigcup_{j\notin\sigma} U_j)$ is nonempty.
The empty intersection is all of `X`, and the empty union is empty. Thus the empty word belongs
exactly when some stimulus lies in none of the `U i`. An empty stimulus space realizes only the
empty code. Neither openness nor convexity is required. See Chen, Frick and Shiu,
Definition 2.1(2) and equation (2.1), p. 46. -/
def Realizes (C : NeuralCode n) (X : Set (EuclideanSpace ℝ (Fin d)))
    (U : Fin n → Set X) : Prop :=
  ∀ σ, σ ∈ C ↔ ((⋂ i, ⋂ (_ : i ∈ σ), U i) \ ⋃ j, ⋃ (_ : j ∉ σ), U j).Nonempty

/-- **Pointwise criterion for a realization.** A family of subsets `U i` of a Euclidean stimulus
space `X` realizes `C` iff, for every word `σ`, membership in `C` is equivalent to the existence
of a stimulus belonging to `U i` exactly for `i ∈ σ`. The stimulus must lie in `X` even when the
word is empty. See Chen, Frick and Shiu, Remark 2.2, p. 46. -/
theorem realizes_iff {C : NeuralCode n} {X : Set (EuclideanSpace ℝ (Fin d))}
    {U : Fin n → Set X} :
    Realizes C X U ↔ ∀ σ, σ ∈ C ↔ ∃ x : X, ∀ i, x ∈ U i ↔ i ∈ σ := by
  classical
  simp only [Realizes, Set.nonempty_def, Set.mem_sdiff, Set.mem_iInter, Set.mem_iUnion, not_exists]
  refine forall_congr' fun σ => iff_congr Iff.rfl (exists_congr fun x => ?_)
  constructor
  · intro h i
    exact ⟨fun hxi => by_contra fun hi => h.2 i hi hxi, h.1 i⟩
  · intro h
    exact ⟨fun i hi => (h i).mpr hi, fun i hi hxi => hi ((h i).mp hxi)⟩

/-- **Open realizations of neural codes.** For any code `C` and any positive dimension `d`, there
exist an open stimulus space `X ⊆ ℝ^d` and sets `U i` open in `X` that realize `C`. Since `X` is
open in the ambient space, so are the corresponding subsets of `ℝ^d`. An empty code may use
`X = ∅`. In this construction, if the empty word is present, its slab is disjoint from every `U i`.
See Curto, Itskov, Veliz-Cuba and Youngs, Lemma 2.1, p. 1576, and the sentence after Chen, Frick
and Shiu, Remark 2.2, p. 46. -/
theorem exists_open_realization (C : NeuralCode n) (hd : 0 < d) :
    ∃ (X : Set (EuclideanSpace ℝ (Fin d))) (U : Fin n → Set X),
      IsOpen X ∧ (∀ i, IsOpen (U i)) ∧ Realizes C X U := by
  classical
  let e : Finset (Fin n) ↪ ℕ :=
    (Fintype.equivFin _).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
  let coordinate : Fin d := ⟨0, hd⟩
  let region (k : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
    (fun x => x coordinate) ⁻¹' Ioo (k : ℝ) ((k : ℝ) + 1)
  let X := ⋃ w : C, region (e w.val)
  let U (i : Fin n) : Set X :=
    Subtype.val ⁻¹' (⋃ w : {w : C // i ∈ w.val}, region (e w.val.val))
  have hopen (k : ℕ) : IsOpen (region k) :=
    isOpen_Ioo.preimage (EuclideanSpace.proj coordinate).continuous
  have uniqueRegion {k l : ℕ} {x : EuclideanSpace ℝ (Fin d)}
      (hk : x ∈ region k) (hl : x ∈ region l) : k = l := by
    by_contra hkl
    have hdisj : Disjoint (Ioo (k : ℝ) ((k : ℝ) + 1)) (Ioo (l : ℝ) ((l : ℝ) + 1)) := by
      simpa only [Function.onFun, Nat.succ_eq_succ, Nat.cast_succ] using
        (Nat.mono_cast (α := ℝ)).pairwise_disjoint_on_Ioo_succ hkl
    exact Set.disjoint_left.mp hdisj hk hl
  have pattern {w : C} {x : X} (hx : x.val ∈ region (e w.val)) (i : Fin n) :
      x ∈ U i ↔ i ∈ w.val := by
    change x.val ∈ (⋃ v : {v : C // i ∈ v.val}, region (e v.val.val)) ↔ _
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨v, hv⟩
      have he := e.injective (uniqueRegion hv hx)
      exact he ▸ v.property
    · intro hi
      exact ⟨⟨w, hi⟩, hx⟩
  refine ⟨X, U, isOpen_iUnion (fun _ => hopen _),
    fun i => (isOpen_iUnion (fun _ : {w : C // i ∈ w.val} => hopen _)).preimage
      continuous_subtype_val, realizes_iff.mpr ?_⟩
  intro σ
  constructor
  · intro hσ
    let w : C := ⟨σ, hσ⟩
    let z : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ => (e σ : ℝ) + 1 / 2
    have hz : z ∈ region (e σ) := by
      change (e σ : ℝ) < (e σ : ℝ) + 1 / 2 ∧ (e σ : ℝ) + 1 / 2 < (e σ : ℝ) + 1
      constructor
      · exact lt_add_of_pos_right _ (by norm_num)
      · gcongr
        norm_num
    exact ⟨⟨z, Set.mem_iUnion.mpr ⟨w, hz⟩⟩, pattern (w := w) hz⟩
  · rintro ⟨x, hx⟩
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp x.property
    have he : σ = w.val := Finset.ext fun i => (hx i).symm.trans (pattern hw i)
    exact he.symm ▸ w.property

end MathlibExt.Combinatorics.NeuralCode
