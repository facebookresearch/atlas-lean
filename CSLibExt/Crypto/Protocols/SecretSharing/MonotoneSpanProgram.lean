/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Crypto.Protocols.SecretSharing.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Monotone span programs and linear secret sharing

Each party has an ordered block of rows. A finite coalition is accepted if its rows span the
first coordinate vector. Over a finite field the program induces a CSLib secret-sharing scheme:
fix the first coordinate to the secret and sample the remaining coordinates uniformly. The
coalition can use any row combination giving the target to recover the secret. For a coalition
that does not span the target, translating the uniform coins along a normalized null vector
changes the secret but not the coalition's shares.

## References

* Amos Beimel, *Secret-Sharing Schemes: A Survey*, Coding and Cryptology, Lecture Notes in
  Computer Science 6639, Springer, 2011, pp. 11–46, §3.5, Definition 4 and Claim 2.
  https://www.cs.bgu.ac.il/~beimel/Papers/Survey.pdf
* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
  §22.5.2, Definitions 22.21–22.23 and Construction 22.2.
  https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf
* E. F. Brickell, *Some ideal secret sharing schemes*, Journal of Combinatorial Mathematics
  and Combinatorial Computing 6 (1989), pp. 105–113, the one-row-per-party construction.
* M. Karchmer and A. Wigderson, *On span programs*, 8th Annual Structure in Complexity Theory
  Conference (1993), pp. 102–111, the span program construction.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.SecretSharing

/-- **Monotone span program data.** A program assigns to each party `p` a matrix with
`rows p` ordered rows and `d + 1` columns. The first column is distinguished, so there is
always at least one column; a party may have zero rows. This is the party-block presentation
of Beimel, §3.5, Definition 4. -/
structure MonotoneSpanProgram (F Party : Type*) (d : ℕ) where
  /-- **Row counts.** The number of rows assigned to each party. -/
  rows : Party → ℕ
  /-- **Party matrices.** The ordered rows assigned to each party, each of width `d + 1`. -/
  matrix : (p : Party) → Matrix (Fin (rows p)) (Fin (d + 1)) F

namespace MonotoneSpanProgram

open Matrix
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)

variable {F Party : Type*} {d : ℕ} [Field F] (P : MonotoneSpanProgram F Party d)

/-- **Acceptance.** A finite coalition `S` is accepted when the first coordinate vector
$e_1 = (1, 0, \dots, 0)$ belongs to the linear span over `F` of all rows belonging to its
members. In particular, the empty coalition has no rows. This is Beimel, §3.5, Definition 4. -/
def Accepts (S : Finset Party) : Prop :=
  Pi.single 0 1 ∈ Submodule.span F (Set.range fun i : Σ p : S, Fin (P.rows p) => P.matrix i.1 i.2)

/-- **Recombination coefficients.** A finite coalition is accepted if and only if some
linear combination of its rows equals the first coordinate vector. -/
theorem accepts_iff_exists_coefficients (S : Finset Party) :
    P.Accepts S ↔ ∃ c : (Σ p : S, Fin (P.rows p)) → F,
      ∑ i, c i • P.matrix i.1 i.2 = Pi.single 0 1 :=
  Submodule.mem_span_range_iff_exists_fun F

/-- **Monotonicity of acceptance.** Enlarging a finite coalition preserves acceptance. -/
theorem accepts_mono : Monotone P.Accepts := by
  intro S T hST hS
  apply Submodule.span_mono _ hS
  rintro _ ⟨⟨p, i⟩, rfl⟩
  exact ⟨⟨⟨p, hST p.property⟩, i⟩, rfl⟩

private def shareList (r : Fin d → F) (z : F) (p : Party) : List F :=
  List.ofFn (P.matrix p *ᵥ Fin.cons z r)

private theorem recombine_shareList (S : Finset Party) (c : (Σ p : S, Fin (P.rows p)) → F)
    (hc : ∑ i, c i • P.matrix i.1 i.2 = Pi.single 0 1) (r : Fin d → F) (z : F) :
    ∑ i, c i * (P.shareList r z i.1).getD i.2.val 0 = z := by
  let M : Matrix (Σ p : S, Fin (P.rows p)) (Fin (d + 1)) F :=
    of fun i => P.matrix i.1 i.2
  have hM : c ᵥ* M = Pi.single 0 1 := by
    rw [Matrix.vecMul_eq_sum]
    exact hc
  simp only [shareList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt, dite_eq_left,
    Option.getD_some]
  change c ⬝ᵥ M *ᵥ Fin.cons z r = z
  rw [Matrix.dotProduct_mulVec, hM, single_one_dotProduct, Fin.cons_zero]

private theorem exists_normalized_null_vector (S : Finset Party) (hS : ¬ P.Accepts S) :
    ∃ w : Fin (d + 1) → F, w 0 = 1 ∧ ∀ p : S, P.matrix p *ᵥ w = 0 := by
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hS inferInstance
  let g := (f (Pi.single 0 1))⁻¹ • f
  let b := Pi.basisFun F (Fin (d + 1))
  refine ⟨fun j => g (b j), ?_, ?_⟩
  · simp [b, g, hf]
  intro p
  ext i
  let x := P.matrix p i
  have hx : f x = 0 := by
    have hm := Submodule.mem_map_of_mem (f := f)
      (Submodule.subset_span (R := F) (Set.mem_range_self (f := fun i : Σ p : S, Fin (P.rows p) =>
        P.matrix i.1 i.2) ⟨p, i⟩))
    rwa [hmap, Submodule.mem_bot] at hm
  have hg := congrArg g (b.sum_repr x)
  simp only [map_sum, map_smul, smul_eq_mul] at hg
  change x ⬝ᵥ (fun j => g (b j)) = 0
  simpa [dotProduct, b, g, hx] using hg

private theorem viewDistOf_shareList_eq [Fintype F] (S : Finset Party) (hS : ¬ P.Accepts S)
    (z z' : F) :
    viewDistOf (uniformOfFintype (Fin d → F)) P.shareList S z =
      viewDistOf (uniformOfFintype (Fin d → F)) P.shareList S z' := by
  obtain ⟨w, hw₀, hw⟩ := P.exists_normalized_null_vector S hS
  let e : (Fin d → F) ≃ (Fin d → F) := Equiv.addRight ((z' - z) • fun i => w i.succ)
  have hshift (r : Fin d → F) : Fin.cons z' (e r) = Fin.cons z r + (z' - z) • w := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [hw₀, sub_eq_add_neg, add_comm z, add_assoc]
    · rfl
  have hshare (r : Fin d → F) (p : S) : P.shareList r z p = P.shareList (e r) z' p := by
    simp [shareList, hshift, Matrix.mulVec_add, Matrix.mulVec_smul, hw p]
  unfold viewDistOf
  conv_rhs => rw [← uniformOfFintype_map_equiv e, PMF.map_comp]
  congr 1
  funext r p
  exact hshare r p

variable [Fintype F]

/-- **Linear secret sharing from a span program.** Over the finite field `F`, sample
`r : Fin d → F` uniformly, and give party `p` the entries of $M_p(z,r)^{\mathsf T}$ as a
list in row order. The scheme authorizes exactly the accepted coalitions. It reconstructs
using a chosen recombination vector when authorized (missing list entries are read as zero),
and returns zero otherwise. The authorized reconstruction is correct for every seed, and
unauthorized views have identical distributions for all secrets. With `d = 0` the only seed is
empty, and a party with no rows receives the empty list. See Beimel, §3.5, Claim 2, and
Boneh and Shoup, Construction 22.2 and Definition 22.22. -/
noncomputable def toScheme : Scheme F (Fin d → F) Party (List F) where
  gen := uniformOfFintype _
  share r z p := List.ofFn (P.matrix p *ᵥ Fin.cons z r)
  authorized := P.Accepts
  authorized_mono := P.accepts_mono
  reconstruct S v := by
    classical
    exact if h : P.Accepts S then
      ∑ i, ((P.accepts_iff_exists_coefficients S).mp h).choose i * (v i.1).getD i.2.val 0
    else 0
  correct r z S h := by
    classical
    rw [dite_eq_left h]
    exact P.recombine_shareList S _ ((P.accepts_iff_exists_coefficients S).mp h).choose_spec r z
  view_indist S h z z' := by
    exact P.viewDistOf_shareList_eq S h z z'

/-- **Uniform seed law.** The scheme samples uniformly from all length-`d` vectors over `F`. -/
theorem toScheme_gen : P.toScheme.gen = uniformOfFintype (Fin d → F) := rfl

/-- **Ordered shares.** For every seed and secret, a party's list contains its matrix-vector
product in row order. -/
theorem toScheme_share (r : Fin d → F) (z : F) (p : Party) :
    P.toScheme.share r z p = List.ofFn (P.matrix p *ᵥ Fin.cons z r) := rfl

/-- **Authorization.** The derived scheme authorizes exactly the finite coalitions accepted
by the span program. -/
theorem toScheme_authorized_iff (S : Finset Party) : P.toScheme.authorized S ↔ P.Accepts S :=
  Iff.rfl

/-- **Reconstruction by any recombination vector.** If the coefficients `c` combine the
coalition's rows to give $e_1$, the same coefficients applied to the corresponding share
entries recover `z` for every seed `r` of the finite-field scheme. See Beimel, §3.5, proof
of Claim 2. -/
theorem reconstruct_of_coefficients (S : Finset Party) (c : (Σ p : S, Fin (P.rows p)) → F)
    (hc : ∑ i, c i • P.matrix i.1 i.2 = Pi.single 0 1) (r : Fin d → F) (z : F) :
    ∑ i, c i * (P.toScheme.share r z i.1).getD i.2.val 0 = z :=
  P.recombine_shareList S c hc r z

/-- **Share-law equivalence.** Two span programs over the same finite field and with the same
party type are equivalent if, for each secret, their schemes have identical full joint laws
of ordered share lists (including their lengths). The numbers of random coordinates may differ.
This is Boneh and Shoup, §22.5.2.3, Definition 22.23, with an arbitrary finite field in place of
$\mathbb{Z}_q$ for prime $q$. -/
def ShareLawEquivalent {e : ℕ} (Q : MonotoneSpanProgram F Party e) : Prop :=
  ∀ z, P.toScheme.shareDist z = Q.toScheme.shareDist z

/-- **Comparing joint share laws.** Pointwise equality of the CSLib full-share distributions
is necessary and sufficient for equivalence of programs over the same finite field and parties,
even when their seed dimensions differ. -/
theorem shareLawEquivalent_iff {e : ℕ} (Q : MonotoneSpanProgram F Party e) :
    P.ShareLawEquivalent Q ↔ ∀ z, P.toScheme.shareDist z = Q.toScheme.shareDist z := Iff.rfl

end MonotoneSpanProgram
end Cslib.Crypto.Protocols.SecretSharing
