/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Analysis.Normed.Module.Basic

/-! # Embedding a space by weighting its local coordinates -/

public section

open Set Filter Topology Function
namespace PartitionOfUnity.WeightedCharts
variable {ι X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : ι → Set X} (f : PartitionOfUnity ι X univ) (h : ∀ i, U i → E)

private noncomputable def coord (i : ι) (x : X) : E := by
  classical exact if hx : x ∈ U i then h i ⟨x, hx⟩ else 0

/-- **The partition-weighted chart map.**
For a partition of unity $(w_i)$ on $X$ and maps $h_i:U_i\to E$ into a real normed vector space,
a point $x$ is sent to the family whose $i$-th block in $E\times\mathbb R$ is
$(w_i(x)h_i(x),w_i(x))$ if $x\in U_i$ and $(0,w_i(x))$ otherwise.

Source: The map for finitely many Euclidean charts is defined in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.21x.1, p. 105. The form for an arbitrary index set and target normed space is
derived here. -/
noncomputable def blocks (x : X) (i : ι) : E × ℝ :=
  (f i x • coord h i x, f i x)

lemma block_of_mem (i : ι) {x : X} (hx : x ∈ U i) :
    blocks f h x i = (f i x • h i ⟨x, hx⟩, f i x) := by simp [blocks, coord, hx]

lemma recover (i : ι) {x : X} (hx : x ∈ U i) (hw : f i x ≠ 0) :
    (blocks f h x i).2⁻¹ • (blocks f h x i).1 = h i ⟨x, hx⟩ := by
  rw [block_of_mem f h i hx]; exact inv_smul_smul₀ hw _

private lemma weight_mem (sub : f.IsSubordinate U) {i : ι} {x : X} (hx : f i x ≠ 0) :
    x ∈ U i := sub i (subset_closure hx)

lemma block_of_notMem (sub : f.IsSubordinate U) (i : ι) {x : X} (hx : x ∉ U i) :
    blocks f h x i = (0, 0) := by
  have e : f i x = 0 := by_contra fun hn => hx (weight_mem f sub hn)
  simp [blocks, e]

private lemma continuous_blocks (op : ∀ i, IsOpen (U i)) (sub : f.IsSubordinate U)
    (emb : ∀ i, IsEmbedding (h i)) : Continuous (blocks f h) := by
  apply continuous_pi; intro i
  have hh : ContinuousOn (coord h i) (U i) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (emb i).continuous.congr fun x => by simp [coord, x.property]
  exact (f.continuous_smul (fun x hx => (hh x (sub i hx)).continuousAt ((op i).mem_nhds
    (sub i hx)))).prodMk (f i).continuous

/-- **A subordinate partition of unity combines chart embeddings into a product embedding.**
Let $X$ be a topological space, $U_i$ open subsets, and $h_i:U_i\to E$ embeddings into a real
normed vector space. Let $(w_i)$ be a partition of unity on $X$ with the closure of each nonzero
set of $w_i$ contained in $U_i$. The map to $\prod_i(E\times\mathbb R)$ whose $i$-th block is
$(w_i(x)h_i(x),w_i(x))$ on $U_i$ and $(0,0)$ elsewhere is a topological embedding.

Source: The finite Euclidean case is posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev
and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.21x.1, p. 105. The statement for an arbitrary index set and target normed
space is derived here. -/
theorem isEmbedding (op : ∀ i, IsOpen (U i)) (sub : f.IsSubordinate U)
    (emb : ∀ i, IsEmbedding (h i)) : IsEmbedding (blocks f h) := by
  classical
  constructor
  · apply isInducing_iff_nhds.mpr; intro x
    refine le_antisymm (tendsto_iff_comap.mp ((continuous_blocks f h op sub emb).tendsto x)) ?_
    let l := comap (blocks f h) (𝓝 (blocks f h x))
    obtain ⟨i, hi⟩ := f.exists_pos (mem_univ x)
    have hx := weight_mem f sub hi.ne'
    let a : U i := ⟨x, hx⟩
    let lift (y : X) : U i := if hy : y ∈ U i then ⟨y, hy⟩ else a
    have hv : Tendsto (fun y => blocks f h y i) l (𝓝 (blocks f h x i)) :=
      ((continuous_apply i).tendsto (blocks f h x)).comp (tendsto_comap (f := blocks f h))
    have h₂ := (continuous_snd.tendsto (blocks f h x i)).comp hv
    have h₁ := (continuous_fst.tendsto (blocks f h x i)).comp hv
    have hw : ∀ᶠ y in l, f i y ≠ 0 := h₂ (isOpen_ne.mem_nhds hi.ne')
    have hd := (h₂.inv₀ hi.ne').smul h₁
    rw [recover f h i hx hi.ne'] at hd
    have hl : Tendsto lift l (𝓝 a) := (emb i).tendsto_nhds_iff.mpr <| hd.congr' <| by
      filter_upwards [hw] with y hy
      simpa [lift, weight_mem f sub hy] using recover f h i (weight_mem f sub hy) hy
    change Tendsto id l (𝓝 x)
    exact (continuous_subtype_val.continuousAt.tendsto.comp hl).congr' <| by
      filter_upwards [hw] with y hy; simp [lift, weight_mem f sub hy, a]
  · intro x y e
    obtain ⟨i, hi⟩ := f.exists_pos (mem_univ x)
    have eqi := congrFun e i
    have ew : f i x = f i y := congrArg Prod.snd eqi
    have hx := weight_mem f sub hi.ne'
    have hy := weight_mem f sub (ew ▸ hi.ne')
    have he := congrArg (fun p : E × ℝ => p.2⁻¹ • p.1) eqi
    change (blocks f h x i).2⁻¹ • (blocks f h x i).1 =
      (blocks f h y i).2⁻¹ • (blocks f h y i).1 at he
    rw [recover f h i hx hi.ne', recover f h i hy (ew ▸ hi.ne')] at he
    exact congrArg Subtype.val ((emb i).injective he)

private def flatten (k n : ℕ) : (Fin k → (Fin n → ℝ) × ℝ) ≃ₜ (Fin (k * (n + 1)) → ℝ) :=
  let append := ((Homeomorph.refl (Fin n → ℝ)).prodCongr
    (Homeomorph.piUnique (fun _ : Fin 1 => ℝ)).symm).trans (Fin.appendHomeomorph n 1)
  (Homeomorph.piCongrRight fun _ : Fin k => append).trans
    (Homeomorph.piCurry.symm.trans (Homeomorph.piCongrLeft (Y := fun _ => ℝ) finProdFinEquiv))

/-- **A finite open cover by Euclidean subspaces gives a Euclidean embedding for normal spaces.**
Let a normal topological space $X$ be covered by $k$ open sets, each admitting an embedding into
$\mathbb R^n$. Then $X$ embeds in the product of $k$ blocks $\mathbb R^n\times\mathbb R$,
a Euclidean space of dimension $k(n+1)$. The chart images need not be open.

Source: Derived here from the partition-supported construction posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.21x.1, p. 105. Problem 19.21x there states the conclusion for an arbitrary
topological space; normality is assumed here to obtain the subordinate partition of unity. -/
theorem exists_of_normal [NormalSpace X] {k n : ℕ} (U : Fin k → Set X)
    (op : ∀ i, IsOpen (U i)) (cover : univ ⊆ ⋃ i, U i) (h : ∀ i, U i → Fin n → ℝ)
    (emb : ∀ i, IsEmbedding (h i)) : ∃ F : X → Fin (k * (n + 1)) → ℝ, IsEmbedding F := by
  obtain ⟨f, sub⟩ := exists_isSubordinate_of_locallyFinite isClosed_univ U op
    (locallyFinite_of_finite _) cover
  exact ⟨flatten k n ∘ blocks f h, (flatten k n).isEmbedding.comp (isEmbedding f h op sub emb)⟩

end PartitionOfUnity.WeightedCharts
