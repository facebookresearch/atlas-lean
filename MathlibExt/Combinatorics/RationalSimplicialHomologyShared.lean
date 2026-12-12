/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Finset.Lattice.Fold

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

section Signs

variable {ι : Type*} [LinearOrder ι]

/-- Removing an element $u$ of a finite set $T$ lowers the number of elements below $w$ by one
when $u < w$ and leaves it unchanged otherwise:
$\#\{t \in T \setminus \{u\} \mid t < w\} + [u < w] = \#\{t \in T \mid t < w\}$. -/
theorem card_filter_erase_add_ite {T : Finset ι} {u : ι} (hu : u ∈ T) (w : ι) :
    ((T.erase u).filter (· < w)).card + (if u < w then 1 else 0) = (T.filter (· < w)).card := by
  rw [Finset.filter_erase]
  split_ifs with h
  · rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu, h⟩)]
    have : 0 < (T.filter (· < w)).card := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, h⟩⟩
    omega
  · rw [Finset.erase_eq_of_notMem (by simp [h])]
    simp

/-- **Removing two elements in either order.** For distinct elements $u, w$ of a finite subset
$T$ of a linearly ordered type and any commutative ring $R$, writing
$s(v, S) = (-1)^{\#\{t \in S \mid t < v\}}$,
$s(u, T)\, s(w, T \setminus \{u\}) + s(w, T)\, s(u, T \setminus \{w\}) = 0$. -/
theorem neg_one_pow_mul_neg_one_pow_erase_add {R : Type*} [CommRing R] {T : Finset ι} {u w : ι}
    (hu : u ∈ T) (hw : w ∈ T) (huw : u ≠ w) :
    (-1 : R) ^ (T.filter (· < u)).card * (-1) ^ ((T.erase u).filter (· < w)).card +
      (-1) ^ (T.filter (· < w)).card * (-1) ^ ((T.erase w).filter (· < u)).card = 0 := by
  have h1 := card_filter_erase_add_ite hu w
  have h2 := card_filter_erase_add_ite hw u
  rw [← h1, ← h2]
  rcases lt_or_gt_of_ne huw with h | h
  · simp only [h, ite_true, not_lt.mpr h.le, ite_false, pow_add, pow_one, add_zero]
    ring
  · simp only [h, ite_true, not_lt.mpr h.le, ite_false, pow_add, pow_one, add_zero]
    ring

/-- **Double alternating sums vanish.** For a finite subset $T$ of a linearly ordered type, a
commutative ring $R$, an $R$-module $A$ and any map $G$ from finite sets to $A$, writing
$s(v, S) = (-1)^{\#\{t \in S \mid t < v\}}$,
$\sum_{u \in T} \sum_{w \in T \setminus \{u\}} s(u, T)\, s(w, T \setminus \{u\}) \cdot
G(T \setminus \{u, w\}) = 0$. -/
theorem sum_sum_neg_one_pow_smul_eq_zero {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (T : Finset ι) (G : Finset ι → A) :
    ∑ u ∈ T, ∑ w ∈ T.erase u, ((-1 : R) ^ (T.filter (· < u)).card *
      (-1) ^ ((T.erase u).filter (· < w)).card) • G ((T.erase u).erase w) = 0 := by
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨u, w⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp
    obtain ⟨hu, hwu, hw⟩ := hp
    have hG : (T.erase w).erase u = (T.erase u).erase w := Finset.erase_right_comm
    simp only [hG, ← add_smul]
    rw [neg_one_pow_mul_neg_one_pow_erase_add hu hw (Ne.symm hwu), zero_smul]
  · rintro ⟨u, w⟩ hp _ h
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp
    simp only [Sigma.mk.injEq] at h
    exact hp.2.1 h.1
  · rintro ⟨u, w⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp ⊢
    exact ⟨hp.2.2, Ne.symm hp.2.1, hp.1⟩
  · rintro ⟨u, w⟩ _
    rfl

end Signs

/-- **Interval-closed families.** A family $T$ of finite subsets of $\mathbb{N}$ is closed under
intervals when every finite set $\tau$ with $\rho \subseteq \tau \subseteq \sigma$ for some
$\rho, \sigma \in T$ belongs to $T$. -/
def IsIntervalClosedFamily (T : Finset (Finset ℕ)) : Prop :=
  ∀ ρ ∈ T, ∀ σ ∈ T, ∀ τ, ρ ⊆ τ → τ ⊆ σ → τ ∈ T

/-- A simplicial complex is closed under intervals. -/
theorem IsSimplicialComplex.isIntervalClosedFamily {K : Finset (Finset ℕ)}
    (hK : IsSimplicialComplex K) : IsIntervalClosedFamily K :=
  fun _ _ σ hσ τ _ hτ => hK σ hσ τ hτ

/-- The coefficient of $\tau$ in the boundary of $\sigma$, for arbitrary finite sets. -/
private def boundaryCoeff (τ σ : Finset ℕ) : ℚ :=
  ∑ v ∈ σ, if σ.erase v = τ then (-1) ^ (σ.filter (· < v)).card else 0

private theorem boundaryCoeff_eq_zero_of_not_subset {ρ τ : Finset ℕ} (h : ¬ ρ ⊆ τ) :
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
  have key := sum_sum_neg_one_pow_smul_eq_zero (R := ℚ) σ.1
    (fun S => if S = ρ.1 then (1 : ℚ) else 0)
  rw [← key]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [boundaryCoeff, Finset.mul_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> ring

end MathlibExt.Combinatorics.RationalSimplicialHomologyShared
