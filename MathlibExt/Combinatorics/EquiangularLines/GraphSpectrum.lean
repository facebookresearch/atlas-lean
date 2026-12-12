/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EquiangularLines.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Top eigenvalues of adjacency matrices

Rayleigh-quotient facts about `topEig G S`, the largest eigenvalue of the adjacency matrix of the
subgraph of a finite simple graph `G` induced on a vertex set `S`.

## Main results

* `adjQuad_le_topEig`: $x^\top A_G x \le \lambda_1(G[S])\, x^\top x$ for $x$ supported on $S$.
* `exists_nonneg_eq_topEig`: the supremum is attained at a nonnegative unit vector.
* `mulVec_eq_topEig_smul`: a vector attaining it is an eigenvector on $S$.
* `adjMatrix_pow_apply_self_le`: the number of closed walks of length $2r$ at $v$ is at most
  $\lambda_1(G_r(v))^{2r}$, where $G_r(v)$ is the subgraph induced on the ball of radius $r$.
* `finrank_ker_mul_pow_le_trace`: $\dim\ker(\mu I - A_G)\,\mu^{2s} \le \operatorname{tr} A_G^{2s}$.
* `spectralRadius_adjMatrix`: the spectral radius of $A_G$ is `topEig G univ`.
* `topEig_induce`: `topEig` of an induced subgraph is `topEig` of its vertex set.

Auxiliary facts shared with later files: `dotProduct_abs_abs` ($|x|^\top |x| = x^\top x$),
`mulVec_dotProduct_le` (a bound on the quadratic form of a symmetric matrix bounds its operator
norm), and `extend_val_restrict`, `dotProduct_extend_val`, `adjMatrix_mulVec_extend_val`,
`adjQuad_extend_val` (extension by zero from a vertex set to all vertices).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.EquiangularLines

open Matrix

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### Auxiliary lemmas -/

omit [Fintype V] in
private lemma adjMatrix_nonneg (u w : V) : 0 ≤ G.adjMatrix ℝ u w := by
  rw [SimpleGraph.adjMatrix_apply]
  split_ifs <;> norm_num

/-- **Absolute values preserve length.** For a real vector $x$ indexed by a finite type, the
entrywise absolute value $|x| = (|x_v|)_v$ satisfies $|x|^\top |x| = x^\top x$. Standard fact,
derived here. -/
theorem dotProduct_abs_abs (x : V → ℝ) :
    (fun v => |x v|) ⬝ᵥ (fun v => |x v|) = x ⬝ᵥ x := by
  simp [dotProduct, abs_mul_abs_self]

private lemma continuous_adjQuad : Continuous (adjQuad G) :=
  Continuous.dotProduct continuous_id (Continuous.matrix_mulVec continuous_const continuous_id)

private lemma isCompact_unitSet (S : Set V) :
    IsCompact {x : V → ℝ | SupportedOn S x ∧ x ⬝ᵥ x = 1} := by
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ ?_
  · rw [Set.ofPred_and]
    refine IsClosed.inter ?_ ?_
    · simp only [SupportedOn, Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply v) continuous_const
    · exact isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const
  · rintro x ⟨-, hx⟩ v -
    have hx' : ∑ i, x i * x i = 1 := hx
    have h : x v * x v ≤ 1 := hx' ▸ Finset.single_le_sum (f := fun i => x i * x i)
      (fun i _ => mul_self_nonneg (x i)) (Finset.mem_univ v)
    exact abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr h)

private lemma bddAbove_image (S : Set V) :
    BddAbove (adjQuad G '' {x : V → ℝ | SupportedOn S x ∧ x ⬝ᵥ x = 1}) :=
  ((isCompact_unitSet S).image (continuous_adjQuad G)).bddAbove

private lemma single_mem_unitSet [DecidableEq V] {S : Set V} {v : V} (hv : v ∈ S) :
    (Pi.single v 1 : V → ℝ) ∈ {x : V → ℝ | SupportedOn S x ∧ x ⬝ᵥ x = 1} := by
  refine ⟨fun u hu => ?_, by simp⟩
  have : u ≠ v := fun h => hu (h ▸ hv)
  simp [this]

private lemma adjQuad_single [DecidableEq V] (v : V) (t : ℝ) :
    adjQuad G (Pi.single v t) = 0 := by
  simp only [adjQuad, mulVec, dotProduct, Pi.single_apply, SimpleGraph.adjMatrix_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs <;> simp_all

private lemma adjQuad_smul (c : ℝ) (x : V → ℝ) : adjQuad G (c • x) = c ^ 2 * adjQuad G x := by
  simp only [adjQuad, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

private lemma adjQuad_add_single [DecidableEq V] (x : V → ℝ) (v : V) (t : ℝ) :
    adjQuad G (x + Pi.single v t) = adjQuad G x + 2 * t * (G.adjMatrix ℝ *ᵥ x) v := by
  have h := adjQuad_single G v t
  have hc := (G.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm (x := x) (y := Pi.single v t)
  simp only [adjQuad] at h ⊢
  simp only [mulVec_add, dotProduct_add, add_dotProduct, h, hc, single_dotProduct]
  ring

private lemma dotProduct_add_single [DecidableEq V] (x : V → ℝ) (v : V) (t : ℝ) :
    (x + Pi.single v t) ⬝ᵥ (x + Pi.single v t) = x ⬝ᵥ x + 2 * t * x v + t ^ 2 := by
  simp only [dotProduct_add, add_dotProduct, single_dotProduct, dotProduct_single,
    Pi.add_apply, Pi.single_eq_same]
  ring

private lemma adjMatrix_pow_two_mul_apply_self [DecidableEq V] (v : V) (r : ℕ) :
    (G.adjMatrix ℝ ^ (2 * r)) v v = ∑ u, (G.adjMatrix ℝ ^ r) u v ^ 2 := by
  have hs := (G.isSymm_adjMatrix (α := ℝ)).pow r
  rw [two_mul, pow_add, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [hs.apply u v]
  ring

private lemma edist_le_of_adjMatrix_pow_apply_ne_zero [DecidableEq V] {s : ℕ}
    {u v : V} (h : (G.adjMatrix ℝ ^ s) u v ≠ 0) : G.edist v u ≤ s := by
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, Nat.cast_ne_zero] at h
  obtain ⟨⟨p, hp⟩⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h)
  have hp' : p.length = s := hp
  exact (G.edist_le p.reverse).trans (by simp [hp'])

/-- **Operator norm from the quadratic form.** Let $M$ be a real symmetric $V \times V$ matrix,
$V$ finite, and let $l \ge 0$ satisfy $|y^\top M y| \le l\, y^\top y$ for every real vector $y$
indexed by $V$. Then $(My)^\top (My) \le l^2\, y^\top y$ for every such $y$. Standard fact,
derived here. -/
theorem mulVec_dotProduct_le {M : Matrix V V ℝ} (hM : M.IsSymm) {l : ℝ} (hl : 0 ≤ l)
    (hq : ∀ y, |y ⬝ᵥ (M *ᵥ y)| ≤ l * (y ⬝ᵥ y)) (y : V → ℝ) :
    (M *ᵥ y) ⬝ᵥ (M *ᵥ y) ≤ l ^ 2 * (y ⬝ᵥ y) := by
  set z := M *ᵥ y with hz
  have hyz : y ⬝ᵥ (M *ᵥ z) = z ⬝ᵥ z := by rw [hM.dotProduct_mulVec_comm, ← hz]
  have hzy : z ⬝ᵥ y = y ⬝ᵥ z := dotProduct_comm _ _
  have key : ∀ t : ℝ, 4 * t * (z ⬝ᵥ z) ≤ 2 * l * (y ⬝ᵥ y + t ^ 2 * (z ⬝ᵥ z)) := by
    intro t
    have h1 := (le_abs_self _).trans (hq (y + t • z))
    have h2 := (neg_le_abs _).trans (hq (y - t • z))
    simp only [mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct, dotProduct_add,
      sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      ← hz, hyz, hzy] at h1 h2
    linear_combination h1 + h2
  have hzz : 0 ≤ z ⬝ᵥ z := by simpa using dotProduct_star_self_nonneg z
  rcases hl.eq_or_lt with rfl | hlpos
  · nlinarith [key 1]
  · have h := mul_le_mul_of_nonneg_left (key l⁻¹) hl
    have e1 : l * (4 * l⁻¹ * (z ⬝ᵥ z)) = 4 * (z ⬝ᵥ z) := by field_simp
    have e2 : l * (2 * l * (y ⬝ᵥ y + l⁻¹ ^ 2 * (z ⬝ᵥ z))) =
        2 * l ^ 2 * (y ⬝ᵥ y) + 2 * (z ⬝ᵥ z) := by field_simp
    linarith

private lemma topEig_empty : topEig G ∅ = 0 := by
  have : {x : V → ℝ | SupportedOn ∅ x ∧ x ⬝ᵥ x = 1} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx h1
    have : x = 0 := funext fun v => hx v (Set.notMem_empty v)
    simp [this] at h1
  simp [topEig, this]

/-- **Rayleigh bound.** For $x$ supported on $S$, $x^\top A_G x \le \lambda_1(G[S])\,x^\top x$,
where $\lambda_1(G[S])$ is `topEig G S`. -/
theorem adjQuad_le_topEig {S : Set V} {x : V → ℝ} (hx : SupportedOn S x) :
    adjQuad G x ≤ topEig G S * (x ⬝ᵥ x) := by
  rcases (show 0 ≤ x ⬝ᵥ x by simpa using dotProduct_star_self_nonneg x).eq_or_lt with h0 | hpos
  · have : x = 0 := dotProduct_self_eq_zero.mp h0.symm
    simp [this, adjQuad]
  set c := Real.sqrt (x ⬝ᵥ x) with hc_def
  have hc : 0 < c := Real.sqrt_pos.mpr hpos
  have hc2 : c ^ 2 = x ⬝ᵥ x := Real.sq_sqrt hpos.le
  have hy : c⁻¹ • x ∈ {x : V → ℝ | SupportedOn S x ∧ x ⬝ᵥ x = 1} := by
    refine ⟨fun v hv => by simp [hx v hv], ?_⟩
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, ← hc2]
    field_simp
  have hle : adjQuad G (c⁻¹ • x) ≤ topEig G S := le_csSup (bddAbove_image G S) ⟨_, hy, rfl⟩
  rw [adjQuad_smul, inv_pow, inv_mul_le_iff₀ (by positivity)] at hle
  rwa [← hc2, mul_comm]

/-- **Nonnegativity.** `topEig G S` is nonnegative. -/
theorem topEig_nonneg (S : Set V) : 0 ≤ topEig G S := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · rw [topEig_empty]
  · exact le_csSup_of_le (bddAbove_image G S) ⟨_, single_mem_unitSet hv, rfl⟩
      (adjQuad_single G v 1).ge

/-- **Monotonicity.** `topEig G S` is monotone in $S$. -/
theorem topEig_mono {S T : Set V} (h : S ⊆ T) : topEig G S ≤ topEig G T := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · rw [topEig_empty]
    exact topEig_nonneg G T
  · exact csSup_le_csSup (bddAbove_image G T) ⟨_, _, single_mem_unitSet hv, rfl⟩
      (Set.image_mono fun x hx => ⟨fun u hu => hx.1 u fun h' => hu (h h'), hx.2⟩)

/-- **Absolute values.** $|x^\top A_G x| \le |x|^\top A_G |x|$, where $|x|$ is the entrywise
absolute value. -/
theorem abs_adjQuad_le (x : V → ℝ) : |adjQuad G x| ≤ adjQuad G (fun v => |x v|) := by
  simp only [adjQuad, dotProduct, mulVec]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [abs_mul, abs_of_nonneg (adjMatrix_nonneg G u w)]

/-- **Perron vector.** For nonempty $S$ there is a nonnegative unit vector supported on $S$
attaining `topEig G S`. -/
theorem exists_nonneg_eq_topEig {S : Set V} (hS : S.Nonempty) :
    ∃ x : V → ℝ, SupportedOn S x ∧ (∀ v, 0 ≤ x v) ∧ x ⬝ᵥ x = 1 ∧ adjQuad G x = topEig G S := by
  classical
  obtain ⟨v, hv⟩ := hS
  obtain ⟨x, hxK, hx⟩ := ((isCompact_unitSet S).image (continuous_adjQuad G)).sSup_mem
    ⟨_, _, single_mem_unitSet hv, rfl⟩
  have hmem : (fun v => |x v|) ∈ {x : V → ℝ | SupportedOn S x ∧ x ⬝ᵥ x = 1} :=
    ⟨fun v hv => by simp [hxK.1 v hv], (dotProduct_abs_abs x).trans hxK.2⟩
  refine ⟨_, hmem.1, fun v => abs_nonneg _, hmem.2, le_antisymm
    (le_csSup (bddAbove_image G S) ⟨_, hmem, rfl⟩) ?_⟩
  calc topEig G S = adjQuad G x := hx.symm
    _ ≤ |adjQuad G x| := le_abs_self _
    _ ≤ _ := abs_adjQuad_le G x

/-- **Maximizers are eigenvectors.** If $x$ is supported on $S$ and
$x^\top A_G x = \lambda_1(G[S])\,x^\top x$, then $(A_G x)_v = \lambda_1(G[S])\,x_v$ for every
$v \in S$. -/
theorem mulVec_eq_topEig_smul {S : Set V} {x : V → ℝ} (hx : SupportedOn S x)
    (h : adjQuad G x = topEig G S * (x ⬝ᵥ x)) :
    ∀ v ∈ S, (G.adjMatrix ℝ *ᵥ x) v = topEig G S * x v := by
  classical
  intro v hv
  set l := topEig G S
  set c := l * x v - (G.adjMatrix ℝ *ᵥ x) v
  have key : ∀ t : ℝ, 0 ≤ 2 * t * c + l * t ^ 2 := by
    intro t
    have hsupp : SupportedOn S (x + Pi.single v t) := fun u hu => by
      have : u ≠ v := fun h => hu (h ▸ hv)
      simp [hx u hu, this]
    have := adjQuad_le_topEig G hsupp
    rw [adjQuad_add_single, dotProduct_add_single] at this
    linarith
  have hl1 : 0 < l + 1 := by linarith [topEig_nonneg G S]
  set t := -c / (l + 1)
  have ht : c = -t * (l + 1) := by simp only [t]; field_simp
  have h1 := key t
  rw [ht] at h1
  have ht0 : t = 0 := by nlinarith [sq_nonneg t]
  have hc0 : c = 0 := by rw [ht, ht0]; ring
  linarith

/-- **Closed walks stay in a ball.** For a vertex $v$ and $r \in \mathbb{N}$, the number
$(A_G^{2r})_{vv}$ of closed walks of length $2r$ at $v$ is at most $\lambda_1(G_r(v))^{2r}$,
where $G_r(v)$ is the subgraph induced on the vertices at distance at most $r$ from $v$. -/
theorem adjMatrix_pow_apply_self_le [DecidableEq V] (v : V) (r : ℕ) :
    (G.adjMatrix ℝ ^ (2 * r)) v v ≤ topEig G {u | G.edist v u ≤ r} ^ (2 * r) := by
  set A := G.adjMatrix ℝ with hA
  set T : Set V := {u | G.edist v u ≤ r} with hT
  set l := topEig G T with hl_def
  have hl : 0 ≤ l := topEig_nonneg G T
  classical
  let d : V → ℝ := fun u => if u ∈ T then 1 else 0
  let B : Matrix V V ℝ := diagonal d * A * diagonal d
  have hBt : Bᵀ = B := by
    simp [B, hA, Matrix.transpose_mul, Matrix.mul_assoc]
  have hBmul : ∀ y, B *ᵥ y = diagonal d *ᵥ (A *ᵥ (diagonal d *ᵥ y)) := fun y => by
    simp only [B, ← mulVec_mulVec]
  have hDdot : ∀ y w : V → ℝ, y ⬝ᵥ (diagonal d *ᵥ w) = (diagonal d *ᵥ y) ⬝ᵥ w := by
    intro y w
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun u _ => by ring
  have hq : ∀ y, |y ⬝ᵥ (B *ᵥ y)| ≤ l * (y ⬝ᵥ y) := by
    intro y
    set w := diagonal d *ᵥ y with hw
    have hyB : y ⬝ᵥ (B *ᵥ y) = adjQuad G w := by rw [hBmul, hDdot]; rfl
    have hsupp : SupportedOn T (fun u => |w u|) := fun u hu => by
      simp [hw, mulVec_diagonal, d, hu]
    have hww : w ⬝ᵥ w ≤ y ⬝ᵥ y := by
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hu : u ∈ T
      · simp [hw, mulVec_diagonal, d, hu]
      · simp [hw, mulVec_diagonal, d, hu, mul_self_nonneg]
    calc |y ⬝ᵥ (B *ᵥ y)| = |adjQuad G w| := by rw [hyB]
      _ ≤ adjQuad G (fun u => |w u|) := abs_adjQuad_le G w
      _ ≤ l * ((fun u => |w u|) ⬝ᵥ (fun u => |w u|)) := adjQuad_le_topEig G hsupp
      _ ≤ l * (y ⬝ᵥ y) := by rw [dotProduct_abs_abs]; exact mul_le_mul_of_nonneg_left hww hl
  let w : ℕ → V → ℝ := fun s u => (A ^ s) u v
  have hAw : ∀ s, A *ᵥ w s = w (s + 1) := fun s => by
    funext u
    simp [w, mulVec, dotProduct, pow_succ', Matrix.mul_apply]
  have hDw : ∀ s ≤ r, diagonal d *ᵥ w s = w s := by
    intro s hs
    funext u
    rw [mulVec_diagonal]
    by_cases hu : u ∈ T
    · simp [d, hu]
    · have h0 : w s u = 0 := by
        by_contra h
        exact hu ((edist_le_of_adjMatrix_pow_apply_ne_zero G h).trans (by exact_mod_cast hs))
      simp [h0]
  have hind : ∀ s ≤ r, w s ⬝ᵥ w s ≤ l ^ (2 * s) := by
    intro s
    induction s with
    | zero => intro _; simp [w, dotProduct, Matrix.one_apply]
    | succ s ih =>
      intro hs
      have hBw : B *ᵥ w s = w (s + 1) := by
        rw [hBmul, hDw s (by omega), hAw, hDw (s + 1) hs]
      rw [← hBw]
      calc (B *ᵥ w s) ⬝ᵥ (B *ᵥ w s) ≤ l ^ 2 * (w s ⬝ᵥ w s) := mulVec_dotProduct_le hBt hl hq _
        _ ≤ l ^ 2 * l ^ (2 * s) := mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
        _ = l ^ (2 * (s + 1)) := by ring
  calc (A ^ (2 * r)) v v = w r ⬝ᵥ w r := by
        rw [hA, adjMatrix_pow_two_mul_apply_self]
        simp [w, dotProduct, sq, hA]
    _ ≤ l ^ (2 * r) := hind r le_rfl

/-- **Multiplicity and traces.** For real $\mu$ and $s \in \mathbb{N}$,
$\dim\ker(\mu I - A_G)\cdot\mu^{2s} \le \operatorname{tr}(A_G^{2s})$. -/
theorem finrank_ker_mul_pow_le_trace [DecidableEq V] (μ : ℝ) (s : ℕ) :
    (Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (μ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ))) :
        ℝ) * μ ^ (2 * s) ≤ ∑ v, (G.adjMatrix ℝ ^ (2 * s)) v v := by
  set A := G.adjMatrix ℝ with hA
  set K := LinearMap.ker (Matrix.toLin' (μ • (1 : Matrix V V ℝ) - A)) with hK
  let e := (WithLp.linearEquiv 2 ℝ (V → ℝ)).symm
  set K' : Submodule ℝ (EuclideanSpace ℝ V) := K.map e.toLinearMap with hK'
  have hrank : Module.finrank ℝ K' = Module.finrank ℝ K := LinearEquiv.finrank_map_eq e K
  let b := stdOrthonormalBasis ℝ K'
  let f : Fin (Module.finrank ℝ K') → EuclideanSpace ℝ V := fun i => (b i : EuclideanSpace ℝ V)
  have hf : Orthonormal ℝ f := b.orthonormal.comp_linearIsometry K'.subtypeₗᵢ
  let g : Fin (Module.finrank ℝ K') → V → ℝ := fun i => WithLp.ofLp (f i)
  have hgK : ∀ i, A *ᵥ g i = μ • g i := by
    intro i
    obtain ⟨y, hy, hyf⟩ := Submodule.mem_map.mp (b i).2
    have hgy : g i = y := by simp [g, f, ← hyf, e]
    rw [hK, LinearMap.mem_ker, Matrix.toLin'_apply, sub_mulVec, smul_mulVec, one_mulVec,
      sub_eq_zero] at hy
    rw [hgy, hy]
  have hgpow : ∀ i (n : ℕ), (A ^ n) *ᵥ g i = μ ^ n • g i := by
    intro i n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hgK, smul_smul, pow_succ]
  have hgnorm : ∀ i, ∑ u, g i u ^ 2 = 1 := by
    intro i
    have := EuclideanSpace.real_norm_sq_eq (f i)
    rw [hf.1 i, one_pow] at this
    exact this.symm
  have hs := (G.isSymm_adjMatrix (α := ℝ)).pow s
  have hbessel : ∀ v, ∑ i, (μ ^ s * g i v) ^ 2 ≤ ∑ u, (A ^ s) u v ^ 2 := by
    intro v
    have hB := hf.sum_inner_products_le (WithLp.toLp 2 (fun u => (A ^ s) u v))
      (s := Finset.univ)
    rw [EuclideanSpace.real_norm_sq_eq] at hB
    convert hB using 2 with i
    rw [Real.norm_eq_abs, sq_abs, EuclideanSpace.inner_eq_star_dotProduct]
    congr 1
    have h1 : (A ^ s *ᵥ g i) v = μ ^ s * g i v := by rw [hgpow]; rfl
    rw [← h1]
    simp only [mulVec, dotProduct, star_trivial]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hs.apply u v, mul_comm]
  calc (Module.finrank ℝ K : ℝ) * μ ^ (2 * s)
      = ∑ i : Fin (Module.finrank ℝ K'), μ ^ (2 * s) * ∑ v, g i v ^ 2 := by
        simp [hgnorm, hrank, mul_comm]
    _ = ∑ v, ∑ i, (μ ^ s * g i v) ^ 2 := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_
        ring
    _ ≤ ∑ v, ∑ u, (A ^ s) u v ^ 2 := Finset.sum_le_sum fun v _ => hbessel v
    _ = ∑ v, (A ^ (2 * s)) v v := by simp [hA, adjMatrix_pow_two_mul_apply_self]

/-- **Spectral radius.** For a finite simple graph $G$ on $V$, the spectral radius of its real
adjacency matrix $A_G$ is `ENNReal.ofReal (topEig G univ)`. Here `topEig G univ` is the largest
eigenvalue of $A_G$ when $V$ is nonempty, and $0$ when $V$ is empty. -/
theorem spectralRadius_adjMatrix :
    spectralRadius ℝ (G.adjMatrix ℝ) = ENNReal.ofReal (topEig G Set.univ) := by
  classical
  have hmem : ∀ k : ℝ, k ∈ quasispectrum ℝ (G.adjMatrix ℝ) ↔
      k = 0 ∨ ∃ x : V → ℝ, x ≠ 0 ∧ G.adjMatrix ℝ *ᵥ x = k • x := by
    intro k
    rw [mem_quasispectrum_iff, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not, ← Matrix.exists_mulVec_eq_zero_iff]
    simp [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, sub_eq_zero, eq_comm]
  have hbound : ∀ (k : ℝ) (x : V → ℝ), x ≠ 0 → G.adjMatrix ℝ *ᵥ x = k • x →
      |k| ≤ topEig G Set.univ := by
    intro k x hx0 hx
    have hpos : 0 < x ⬝ᵥ x := by simpa using dotProduct_star_self_pos_iff.2 hx0
    have hq : adjQuad G x = k * (x ⬝ᵥ x) := by
      rw [adjQuad, hx, dotProduct_smul, smul_eq_mul]
    have h1 := (abs_adjQuad_le G x).trans
      (adjQuad_le_topEig G (S := Set.univ) (fun v hv => absurd (Set.mem_univ v) hv))
    rw [dotProduct_abs_abs, hq, abs_mul, abs_of_pos hpos] at h1
    exact le_of_mul_le_mul_right h1 hpos
  simp only [spectralRadius]
  apply le_antisymm
  · refine iSup₂_le fun k hk => ?_
    rcases (hmem k).mp hk with rfl | ⟨x, hx0, hx⟩
    · simp
    · rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (hbound k x hx0 hx)
  · rcases isEmpty_or_nonempty V with hV | hV
    · rw [Set.univ_eq_empty_iff.mpr hV, topEig_empty]
      simp
    · obtain ⟨x, -, -, hx1, hxq⟩ := exists_nonneg_eq_topEig G (S := Set.univ) Set.univ_nonempty
      have hx0 : x ≠ 0 := by
        rintro rfl
        simp at hx1
      have hev : G.adjMatrix ℝ *ᵥ x = topEig G Set.univ • x := by
        funext v
        rw [mulVec_eq_topEig_smul G (fun v hv => absurd (Set.mem_univ v) hv)
          (by rw [hxq, hx1, mul_one]) v (Set.mem_univ v)]
        rfl
      refine le_iSup₂_of_le (topEig G Set.univ) ((hmem _).mpr (Or.inr ⟨x, hx0, hev⟩)) ?_
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_of_nonneg (topEig_nonneg G _)]

/-! ### Extension by zero -/

section ExtendByZero

variable {s : Set V}

omit [Fintype V] in
private lemma extend_val_apply_coe (y : s → ℝ) (t : s) :
    Function.extend Subtype.val y 0 (t : V) = y t :=
  Subtype.val_injective.extend_apply y 0 t

omit [Fintype V] in
private lemma extend_val_apply_of_notMem (y : s → ℝ) {v : V} (hv : v ∉ s) :
    Function.extend Subtype.val y 0 v = 0 :=
  Function.extend_apply' _ _ _ fun ⟨t, ht⟩ => hv (ht ▸ t.2)

private lemma sum_eq_sum_subtype [Fintype s] (f : V → ℝ) (hf : ∀ v ∉ s, f v = 0) :
    ∑ v, f v = ∑ t : s, f t := by
  rw [← Finset.sum_subtype s.toFinset (by simp) f]
  exact (Finset.sum_subset (Finset.subset_univ _)
    (fun v _ hv => hf v (by simpa using hv))).symm

omit [Fintype V] in
/-- **Restricting and extending by zero.** Let $s \subseteq V$ and let $x$ be a real vector
indexed by $V$ that is supported on $s$. Extending the restriction $x|_s : s \to \mathbb{R}$ by
zero, i.e. forming `Function.extend Subtype.val (fun t : s => x t) 0`, gives back $x$. -/
theorem extend_val_restrict {x : V → ℝ} (hx : SupportedOn s x) :
    Function.extend Subtype.val (fun t : s => x t) 0 = x := by
  funext v
  by_cases hv : v ∈ s
  · exact extend_val_apply_coe (fun t : s => x t) ⟨v, hv⟩
  · rw [extend_val_apply_of_notMem _ hv, hx v hv]

/-- **Length of an extension by zero.** Let $V$ be finite, $s \subseteq V$ and
$y : s \to \mathbb{R}$, and let $\tilde y$ be the extension of $y$ by zero,
`Function.extend Subtype.val y 0`, so $\tilde y_v = y_v$ for $v \in s$ and $\tilde y_v = 0$
for $v \notin s$. Then $\tilde y^\top \tilde y = y^\top y$. -/
theorem dotProduct_extend_val [Fintype s] (y : s → ℝ) :
    Function.extend Subtype.val y 0 ⬝ᵥ Function.extend Subtype.val y 0 = y ⬝ᵥ y := by
  simp only [dotProduct]
  rw [sum_eq_sum_subtype (s := s) _ fun v hv => by simp [extend_val_apply_of_notMem y hv]]
  simp

/-- **Adjacency matrix on an extension by zero.** Let $G$ be a finite simple graph on $V$, let
$s \subseteq V$, let $y : s \to \mathbb{R}$ and let $\tilde y$ be its extension by zero,
`Function.extend Subtype.val y 0`. Then for every $t \in s$,
$(A_G \tilde y)_t = (A_{G[s]}\, y)_t$, where $G[s]$ is the subgraph of $G$ induced on $s$. -/
theorem adjMatrix_mulVec_extend_val [Fintype s] [DecidableRel (G.induce s).Adj] (y : s → ℝ)
    (t : s) :
    (G.adjMatrix ℝ *ᵥ Function.extend Subtype.val y 0) t = ((G.induce s).adjMatrix ℝ *ᵥ y) t := by
  simp only [mulVec, dotProduct]
  rw [sum_eq_sum_subtype (s := s) _ fun v hv => by simp [extend_val_apply_of_notMem y hv]]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [extend_val_apply_coe]
  simp [SimpleGraph.adjMatrix_apply]

/-- **Adjacency form on an extension by zero.** Let $G$ be a finite simple graph on $V$, let
$s \subseteq V$, let $y : s \to \mathbb{R}$ and let $\tilde y$ be its extension by zero,
`Function.extend Subtype.val y 0`. Then $\tilde y^\top A_G \tilde y = y^\top A_{G[s]}\, y$,
where $G[s]$ is the subgraph of $G$ induced on $s$. -/
theorem adjQuad_extend_val [Fintype s] [DecidableRel (G.induce s).Adj] (y : s → ℝ) :
    adjQuad G (Function.extend Subtype.val y 0) = adjQuad (G.induce s) y := by
  unfold adjQuad
  simp only [dotProduct]
  rw [sum_eq_sum_subtype (s := s) _ fun v hv => by simp [extend_val_apply_of_notMem y hv]]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [extend_val_apply_coe, adjMatrix_mulVec_extend_val]

end ExtendByZero

/-- **Induced subgraphs.** For a finite simple graph $G$ on $V$ and a finite vertex set $S$,
`topEig` of the induced subgraph $G[S]$ over all of its vertices equals `topEig G S`. Both are
the largest adjacency eigenvalue of $G[S]$ when $S$ is nonempty, and $0$ when $S$ is empty. -/
theorem topEig_induce (S : Finset V) [DecidableRel (G.induce (S : Set V)).Adj] :
    topEig (G.induce (S : Set V)) Set.univ = topEig G S := by
  unfold topEig
  congr 1
  ext r
  constructor
  · rintro ⟨y, ⟨-, hy⟩, rfl⟩
    exact ⟨Function.extend Subtype.val y 0, ⟨fun v hv => extend_val_apply_of_notMem y hv,
      (dotProduct_extend_val y).trans hy⟩, adjQuad_extend_val G y⟩
  · rintro ⟨x, ⟨hxS, hx1⟩, rfl⟩
    refine ⟨fun u => x u, ⟨fun _ h => absurd (Set.mem_univ _) h, ?_⟩, ?_⟩
    · rw [← dotProduct_extend_val, extend_val_restrict hxS, hx1]
    · rw [← adjQuad_extend_val, extend_val_restrict hxS]

end MathlibExt.Combinatorics.EquiangularLines
