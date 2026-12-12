/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Finset.Lattice.Fold
public import MathlibExt.Combinatorics.FinsetSign

/-!
# Rational reduced homology of finite abstract simplicial complexes

Shared helper for the UnsolvedMath entries on Stanley's Positivity Problems 5 and 6
(`MathlibExt/Combinatorics/AcyclicLinksIntervalDecomposition.lean` and
`MathlibExt/Combinatorics/CohenMacaulayPartitionability.lean`), so both speak
about the same complexes, links and Betti numbers.

A finite abstract simplicial complex on the vertex set `ℕ` is a finite family `K` of finite sets
closed under taking subsets; it contains the empty face unless it is the void complex `∅`. The
reduced rational homology is computed from the augmented simplicial chain complex: the faces with
`k` vertices span the chain group in degree `k - 1` (the empty face spans degree `-1`), and the
boundary of a face sends it to the alternating sum of its codimension-one faces, the sign being
`(-1)^i` when the `i`-th smallest vertex (counting from `0`) is removed.

Mathlib's `PreAbstractSimplicialComplex` is not used: its faces are nonempty, so it cannot tell the
void complex (acyclic) from `{∅}` (not acyclic, `H̃_{-1} = ℚ`), which is the link of a facet; the
acyclic-links condition of Problem 5 needs that distinction.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RationalSimplicialHomologyShared

/-- **Finite abstract simplicial complex.** A finite family $K$ of finite subsets of
$\mathbb{N}$ is a simplicial complex when it is closed under taking subsets: for every
$\sigma \in K$ and every $\tau \subseteq \sigma$, we have $\tau \in K$. -/
def IsSimplicialComplex (K : Finset (Finset ℕ)) : Prop :=
  ∀ σ ∈ K, ∀ τ ⊆ σ, τ ∈ K

/- The downward-closure criterion, for use without unfolding `IsSimplicialComplex`. -/
theorem isSimplicialComplex_iff {K : Finset (Finset ℕ)} :
    IsSimplicialComplex K ↔ ∀ σ ∈ K, ∀ τ ⊆ σ, τ ∈ K :=
  Iff.rfl

/-- **Faces with a given number of vertices.** For a finite family $K$ of finite subsets of
$\mathbb{N}$ and $k \in \mathbb{N}$, the faces of $K$ with $k$ vertices are the members
$\sigma \in K$ with exactly $k$ elements (the faces of dimension $k - 1$). -/
def facesOfCard (K : Finset (Finset ℕ)) (k : ℕ) : Finset (Finset ℕ) :=
  K.filter fun σ => σ.card = k

/-- **Simplicial boundary matrix.** For a finite family $K$ of finite subsets of $\mathbb{N}$ and
$k \in \mathbb{N}$, the boundary matrix $\partial_k$ of $K$ is the matrix over $\mathbb{Q}$ whose
rows are indexed by the faces of $K$ with $k$ vertices and whose columns are indexed by the faces
of $K$ with $k + 1$ vertices; its entry at $(\tau, \sigma)$ is $(-1)^i$ when $\tau$ is obtained
from $\sigma$ by removing its $i$-th smallest vertex, counting from $i = 0$, and $0$ otherwise.

It represents the boundary map from the faces with $k + 1$ vertices to the faces with $k$
vertices. For $k = 0$ it is the augmentation: every vertex has entry $1$ in the row of the empty
face. -/
def boundaryMatrix (K : Finset (Finset ℕ)) (k : ℕ) :
    Matrix (facesOfCard K k) (facesOfCard K (k + 1)) ℚ :=
  fun τ σ => ∑ v ∈ σ.1, if σ.1.erase v = τ.1 then (-1) ^ (σ.1.filter (· < v)).card else 0

/-- **Reduced rational Betti numbers.** For a finite family $K$ of finite subsets of $\mathbb{N}$
and $k \in \mathbb{N}$, let $f_k$ be the number of faces of $K$ with $k$ vertices and let
$\partial_k$ be the boundary matrix of $K$ from the faces with $k + 1$ vertices to the faces with
$k$ vertices. The reduced Betti number of $K$ indexed by $k$ is the integer
$f_k - \operatorname{rank} \partial_{k-1} - \operatorname{rank} \partial_k$, with ranks over
$\mathbb{Q}$, where the term $\operatorname{rank} \partial_{k-1}$ is omitted when $k = 0$.

When $K$ is a simplicial complex this is $\dim_{\mathbb{Q}} \tilde H_{k-1}(K; \mathbb{Q})$, the
reduced rational homology in degree $k - 1$, indexed by the number $k$ of vertices of its faces. -/
noncomputable def reducedBetti (K : Finset (Finset ℕ)) (k : ℕ) : ℤ :=
  ((facesOfCard K k).card : ℤ) - (if k = 0 then 0 else ((boundaryMatrix K (k - 1)).rank : ℤ)) -
    (boundaryMatrix K k).rank

/-- **Rationally acyclic complexes.** A finite family $K$ of finite subsets of $\mathbb{N}$ is
rationally acyclic when its reduced Betti number indexed by $k$ is $0$ for every $k \in \mathbb{N}$.

For a simplicial complex this says that all reduced rational homology of $K$ vanishes. The void
complex is acyclic; the complex $\{\emptyset\}$ is not, since
$\tilde H_{-1}(\{\emptyset\}; \mathbb{Q}) = \mathbb{Q}$. -/
def IsRationallyAcyclic (K : Finset (Finset ℕ)) : Prop :=
  ∀ k, reducedBetti K k = 0

/-- **Link.** For a finite family $K$ of finite subsets of $\mathbb{N}$ and a finite set
$F \subseteq \mathbb{N}$, the link of $F$ in $K$ is
$\operatorname{link}_K(F) = \{G \in K \mid G \cap F = \emptyset,\ G \cup F \in K\}$. -/
def link (K : Finset (Finset ℕ)) (F : Finset ℕ) : Finset (Finset ℕ) :=
  K.filter fun G => Disjoint G F ∧ G ∪ F ∈ K

/-- **Largest face size.** For a finite family $K$ of finite subsets of $\mathbb{N}$, the largest
face size of $K$ is the maximum number of elements of a member of $K$, and $0$ when $K$ is empty.

For a nonempty simplicial complex it is $\dim K + 1$; it is $0$ for both the void complex
$\emptyset$ and $\{\emptyset\}$. -/
def topCard (K : Finset (Finset ℕ)) : ℕ :=
  K.sup Finset.card

/-- **Facet.** For a finite family $K$ of finite subsets of $\mathbb{N}$, a finite set
$F \subseteq \mathbb{N}$ is a facet of $K$ when $F \in K$ and $F$ is maximal under inclusion in
$K$: every $G \in K$ with $F \subseteq G$ equals $F$. -/
def IsFacet (K : Finset (Finset ℕ)) (F : Finset ℕ) : Prop :=
  F ∈ K ∧ ∀ G ∈ K, F ⊆ G → G = F

/-! ### Signs and the boundary of a boundary -/

/-- **Interval-closed families.** A family $T$ of finite subsets of $\mathbb{N}$ is closed under
intervals when every finite set $\tau$ with $\rho \subseteq \tau \subseteq \sigma$ for some
$\rho, \sigma \in T$ belongs to $T$. -/
def IsIntervalClosedFamily (T : Finset (Finset ℕ)) : Prop :=
  ∀ ρ ∈ T, ∀ σ ∈ T, ∀ τ, ρ ⊆ τ → τ ⊆ σ → τ ∈ T

/-- A simplicial complex is closed under intervals. -/
theorem IsSimplicialComplex.isIntervalClosedFamily {K : Finset (Finset ℕ)}
    (hK : IsSimplicialComplex K) : IsIntervalClosedFamily K :=
  fun _ _ σ hσ τ _ hτ => hK σ hσ τ hτ

/-- **Boundary coefficient.** For finite sets $\tau, \sigma \subseteq \mathbb{N}$, the boundary
coefficient of $\tau$ in $\sigma$ is
$\sum_{v \in \sigma} [\sigma \setminus \{v\} = \tau]\,(-1)^{\#\{w \in \sigma \mid w < v\}}$: it is
$(-1)^i$ when $\tau$ is $\sigma$ with its $i$-th smallest element removed, and $0$ otherwise. -/
def boundaryCoeff (τ σ : Finset ℕ) : ℚ :=
  ∑ v ∈ σ, if σ.erase v = τ then (-1) ^ (σ.filter (· < v)).card else 0

/-- The entries of a boundary matrix are boundary coefficients. -/
theorem boundaryMatrix_apply (K : Finset (Finset ℕ)) (k : ℕ) (τ σ) :
    boundaryMatrix K k τ σ = boundaryCoeff τ.1 σ.1 :=
  rfl

/-- The boundary coefficient of $\rho$ in $\tau$ vanishes unless $\rho \subseteq \tau$. -/
theorem boundaryCoeff_eq_zero_of_not_subset {ρ τ : Finset ℕ} (h : ¬ ρ ⊆ τ) :
    boundaryCoeff ρ τ = 0 := by
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [ite_eq_right_iff]
  rintro rfl
  exact absurd (Finset.erase_subset u τ) h

/-- **The boundary of a boundary vanishes.** For a family $T$ of finite subsets of $\mathbb{N}$
that is closed under intervals and $k \in \mathbb{N}$, the product $\partial_k \partial_{k+1}$ of
consecutive rational boundary matrices of $T$ is zero. -/
theorem boundaryMatrix_mul_boundaryMatrix_eq_zero {T : Finset (Finset ℕ)}
    (hT : IsIntervalClosedFamily T) (k : ℕ) :
    boundaryMatrix T k * boundaryMatrix T (k + 1) = 0 := by
  classical
  ext ρ σ
  rw [Matrix.mul_apply, Matrix.zero_apply]
  change ∑ τ : facesOfCard T (k + 1), boundaryCoeff ρ.1 τ.1 * boundaryCoeff τ.1 σ.1 = 0
  rw [Finset.sum_coe_sort (facesOfCard T (k + 1))
    (fun τ => boundaryCoeff ρ.1 τ * boundaryCoeff τ σ.1)]
  have hρ := Finset.mem_filter.mp ρ.2
  have hσ := Finset.mem_filter.mp σ.2
  have hstep : ∑ τ ∈ facesOfCard T (k + 1), boundaryCoeff ρ.1 τ * boundaryCoeff τ σ.1 =
      ∑ w ∈ σ.1, (-1 : ℚ) ^ (σ.1.filter (· < w)).card * boundaryCoeff ρ.1 (σ.1.erase w) := by
    simp only [boundaryCoeff, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Finset.sum_ite_eq]
    split_ifs with hmem
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    · by_cases hsub : ρ.1 ⊆ σ.1.erase w
      · exfalso
        refine hmem (Finset.mem_filter.mpr ⟨hT _ hρ.1 _ hσ.1 _ hsub (Finset.erase_subset w _), ?_⟩)
        rw [Finset.card_erase_of_mem hw, hσ.2]
        rfl
      · have := boundaryCoeff_eq_zero_of_not_subset hsub
        unfold boundaryCoeff at this
        symm
        trans (-1 : ℚ) ^ (σ.1.filter (· < w)).card * ∑ v ∈ σ.1.erase w,
          (if (σ.1.erase w).erase v = ρ.1 then
            (-1 : ℚ) ^ ((σ.1.erase w).filter (· < v)).card else 0)
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
        · rw [this, mul_zero]
  rw [hstep]
  have key := Finset.sum_sum_neg_one_pow_smul_eq_zero (R := ℚ) σ.1
    (fun S => if S = ρ.1 then (1 : ℚ) else 0)
  rw [← key]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [boundaryCoeff, Finset.mul_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> ring

/-! ### Signs of faces relative to a set -/

/-- **Sign of a face relative to a set.** For finite sets $F, G \subseteq \mathbb{N}$, the sign
of $G$ relative to $F$ is $(-1)^m$, where $m$ is the number of pairs $(w, h)$ with $w \in F$,
$h \in G \setminus F$ and $w < h$. -/
def linkSign (F G : Finset ℕ) : ℚ := (-1) ^ ∑ h ∈ G \ F, (F.filter (· < h)).card

/-- The sign of a face relative to a set is nonzero. -/
theorem linkSign_ne_zero (F G : Finset ℕ) : linkSign F G ≠ 0 :=
  pow_ne_zero _ (by norm_num)

/-- The sign of a face relative to a set squares to $1$. -/
theorem linkSign_mul_self (F G : Finset ℕ) : linkSign F G * linkSign F G = 1 := by
  unfold linkSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-- For $v \notin \tau \cup F$, the sign of $\tau \cup \{v\}$ relative to $F$ is the sign of
$\tau$ relative to $F$ times $(-1)^{\#\{w \in F \mid w < v\}}$. -/
theorem linkSign_insert {F τ : Finset ℕ} {v : ℕ} (hv : v ∉ τ ∪ F) :
    linkSign F (insert v τ) = linkSign F τ * (-1) ^ (F.filter (· < v)).card := by
  unfold linkSign
  rw [Finset.insert_sdiff_of_notMem _ (fun h => hv (Finset.mem_union_right _ h)),
    Finset.sum_insert, pow_add, mul_comm]
  simp only [Finset.mem_sdiff]
  exact fun h => hv (Finset.mem_union_left _ h.1)

/-- For $v \in G$ with $v \notin F$, the sign of $G$ relative to $F$ is the sign of
$G \setminus \{v\}$ relative to $F$ times $(-1)^{\#\{w \in F \mid w < v\}}$. -/
theorem linkSign_eq_linkSign_erase_mul {F G : Finset ℕ} {v : ℕ} (hv : v ∈ G) (hvF : v ∉ F) :
    linkSign F G = linkSign F (G.erase v) * (-1) ^ (F.filter (· < v)).card := by
  conv_lhs => rw [← Finset.insert_erase hv]
  exact linkSign_insert fun h => (Finset.mem_union.1 h).elim (Finset.notMem_erase v G) hvF


end MathlibExt.Combinatorics.RationalSimplicialHomologyShared
