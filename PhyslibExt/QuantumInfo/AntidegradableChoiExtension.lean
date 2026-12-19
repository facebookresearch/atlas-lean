/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.ChannelRepresentations
import QuantumInfo.ForMathlib.HermitianMat.Sqrt
import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.KrausEquivalence

/-!
# Antidegradability and symmetric extension of the Choi state

## i. Overview

A complementary channel can simulate the output precisely when the normalized Choi state has a
symmetric extension on the output side. The environment of the given dilation need not be minimal.

## ii. Results

`antidegradable_iff_symmetricOutputExtension` takes an arbitrary isometry. The final
`isAntidegradable_iff_symmetricOutputExtension` uses Physlib’s bundled predicate.
The reverse implication transports a purification of the extension to the specified
environment by unitary equivalence of zero-padded Kraus families.
-/

noncomputable section
open Matrix
open scoped Matrix ComplexOrder

namespace PhyslibExt.QuantumInfo.Channels
namespace SymmetricExtension

/-- Square complex matrices indexed by a finite system. -/
private abbrev M (ι : Type*) := Matrix ι ι ℂ
/-- Outer product with complex conjugation on the second vector. -/
private abbrev outer {ι : Type*} (v w : ι → ℂ) := vecMulVec v (star w)
/-- Gram matrix entries, with the row amplitude on the left. -/
private abbrev gram {ι ε : Type*} [Fintype ε] (x : ι → ε → ℂ) (i j : ι) :=
  ∑ k, x i k * star (x j k)

private lemma ofK_app {α β κ : Type*} [Fintype α] [Fintype κ] (K : κ → Matrix β α ℂ) (A : M α) :
    MatrixMap.of_kraus K K A = ∑ k, K k * A * (K k)ᴴ := by simp [MatrixMap.of_kraus]

private lemma kraus_outer {α β κ : Type*} [Fintype α] [Fintype κ] (K : κ → Matrix β α ℂ)
    (v w : α → ℂ) : MatrixMap.of_kraus K K (outer v w) =
      ∑ k, outer ((K k) *ᵥ v) ((K k) *ᵥ w) := by
  rw [ofK_app]; simp only [outer, mul_vecMulVec, vecMulVec_mul, star_mulVec]

private lemma gram_transfer {ι ε τ : Type*} [Finite ι] [Fintype ε] [Fintype τ]
    [DecidableEq ε] [Nonempty τ] (x : ι → ε → ℂ) (y : ι → τ → ℂ)
    (eq : ∀ i j, gram x i j = gram y i j) :
    ∃ T : CPTPMap ε τ, ∀ i j, T.map (outer (x i) (x j)) = outer (y i) (y j) := by
  classical
  let := Fintype.ofFinite ι
  let K (e : ε) : Matrix ι Unit ℂ := of fun i _ ↦ x i e
  let L (s : τ) : Matrix ι Unit ℂ := of fun i _ ↦ y i s
  have keq : CompletelyPositiveMap.kraus K = CompletelyPositiveMap.kraus L := by
    apply DFunLike.ext; intro A; ext i j
    simp only [CompletelyPositiveMap.kraus_apply, Matrix.sum_apply, Matrix.mul_apply,
      Fintype.sum_unique, K, L, of_apply, conjTranspose_apply]
    calc ∑ e, x i e * A () () * star (x j e) = A () () * gram x i j := by
           simp [gram, Finset.mul_sum, mul_left_comm, mul_assoc]
         _ = A () () * gram y i j := by rw [eq]
         _ = _ := by simp [gram, Finset.mul_sum, mul_left_comm, mul_assoc]
  -- Apply padded Kraus uniqueness to the two Gram factorizations.
  obtain ⟨U, hu, mix⟩ := CompletelyPositiveMap.exists_unitaryGroup_of_kraus_eq_padded keq
  let o := Classical.choice ‹Nonempty τ›
  let R : Matrix τ ε ℂ := U.submatrix Sum.inr Sum.inl
  let Z : Matrix ε ε ℂ := U.submatrix Sum.inl Sum.inl
  have main (i) : R *ᵥ x i = y i := by
    funext s; have h := congrFun₂ (congrFun mix (Sum.inr s)) i ()
    simpa [K, L, R, CompletelyPositiveMap.mixKraus, Matrix.sum_apply, Fintype.sum_sum_type,
      Matrix.smul_apply, mulVec, dotProduct, submatrix_apply] using h.symm
  have null (i) : Z *ᵥ x i = 0 := by
    funext e; have h := congrFun₂ (congrFun mix (Sum.inl e)) i ()
    simpa [K, L, Z, CompletelyPositiveMap.mixKraus, Matrix.sum_apply, Fintype.sum_sum_type,
      Matrix.smul_apply, mulVec, dotProduct, submatrix_apply] using h.symm
  -- The discarded rows vanish on our input amplitudes. Send any leftover probability
  -- to a fixed output so the resulting map is trace preserving on the entire environment.
  let Q (e : ε) : Matrix τ ε ℂ := of fun s j ↦ if s = o then Z e j else 0
  let F : Unit ⊕ ε → Matrix τ ε ℂ := Sum.elim (fun _ ↦ R) Q
  have complete : ∑ k, (F k)ᴴ * F k = 1 := by
    ext i j; have h := congrFun₂ (mem_unitaryGroup_iff'.mp hu) (Sum.inl i) (Sum.inl j)
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Fintype.sum_sum_type,
      Matrix.one_apply, Sum.inl.injEq] at h
    simpa [F, Q, R, Z, Fintype.sum_sum_type, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply,
      conjTranspose_apply, Matrix.submatrix_apply, add_comm] using h
  have zero (e i) : Q e *ᵥ x i = 0 := by
    funext s; by_cases h : s = o
    · simpa [Q, h, mulVec, dotProduct] using congrFun (null i) e
    · simp [Q, h, mulVec, dotProduct]
  refine ⟨ofKraus F complete, fun i j ↦ ?_⟩; rw [ofKraus_map, kraus_outer]
  simp [F, Fintype.sum_sum_type, main, zero, outer]

-- A vector of amplitudes x(a,b) in the environment for each reference/output pair.
/-- Environment block of the Choi matrix after the output has been traced out. -/
private abbrev envBlock {α β ε : Type*} [Fintype β] (x : α × β → ε → ℂ) (a a' : α) :=
  ∑ b, outer (x (a, b)) (x (a', b))

/-- Exchange the two output copies and leave the reference fixed. -/
private abbrev flip {α β : Type*} (p : (α × β) × β) : (α × β) × β := ((p.1.1, p.2), p.1.2)

/-- Invariance under the output swap, acting on both matrix indices. -/
private def symmetric {α β : Type*} (W : M ((α × β) × β)) :=
  ∀ p q, W (flip p) (flip q) = W p q

private lemma extension_iff {α β ε : Type*} [Finite α] [Fintype β] [Fintype ε]
    [DecidableEq ε] [Nonempty α] [Nonempty β] (x : α × β → ε → ℂ) :
    (∃ D : CPTPMap ε β, ∀ a a' b b', D.map (envBlock x a a') b b' = gram x (a, b) (a', b')) ↔
    ∃ W : M ((α × β) × β), W.PosSemidef ∧ symmetric W ∧ W.traceRight = of (gram x) := by
  classical
  let := Fintype.ofFinite α
  constructor
  · rintro ⟨D, deg⟩
    let R : M ((α × β) × β) := of fun p q ↦ D.map (outer (x p.1) (x q.1)) p.2 q.2
    have pos : R.PosSemidef := by
      obtain ⟨K, rep, _⟩ := exists_kraus_of_cptpMap D
      let F : Matrix ((α × β) × β) (β × ε) ℂ := of fun p i ↦ ((K i) *ᵥ x p.1) p.2
      have eq : R = F * Fᴴ := by
        ext p q
        simp [R, rep, kraus_outer, Matrix.sum_apply, outer, Matrix.mul_apply, F, vecMulVec_apply]
      rw [eq]; exact posSemidef_self_mul_conjTranspose _
    have first : R.traceRight = of (gram x) := by
      ext p q; exact D.TP (outer (x p) (x q))
    let S := R.submatrix flip flip
    have second : S.traceRight = of (gram x) := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      change ∑ k, D.map (outer (x (a, k)) (x (a', k))) b b' = _
      simpa only [envBlock, map_sum, Matrix.sum_apply, of_apply] using deg a a' b b'
    let W := (1 / 2 : ℝ) • (R + S)
    refine ⟨W, (pos.add (pos.submatrix _)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2), ?_, ?_⟩
    · intro p q
      simp only [W, S, Matrix.smul_apply, Matrix.add_apply, submatrix_apply, flip]; rw [add_comm]
    · ext p q; have h := congrFun₂ first p q; have k := congrFun₂ second p q
      change ∑ b, (1 / 2 : ℝ) • (R (p, b) (q, b) + S (p, b) (q, b)) = _
      rw [← Finset.smul_sum, Finset.sum_add_distrib]
      change (1 / 2 : ℝ) • (R.traceRight p q + S.traceRight p q) = _
      rw [h, k]; simp [Complex.real_smul]; ring
  · rintro ⟨W, pos, swap, marg⟩
    let F := HermitianMat.sqrt (⟨W, pos.isHermitian⟩ : HermitianMat ((α × β) × β) ℂ)
    have sq : F.mat * F.matᴴ = W := by
      rw [HermitianMat.conjTranspose_mat]
      exact HermitianMat.sqrt_sq (HermitianMat.zero_le_iff.mpr pos)
    let y (p : α × β) (k : β × ((α × β) × β)) := F.mat (p, k.1) k.2
    have block (p q : α × β) (c c' : β) :
        ∑ f, y p (c, f) * star (y q (c', f)) = W (p, c) (q, c') := congrFun₂ sq (p, c) (q, c')
    have eq (p q) : gram x p q = gram y p q := by
      change _ = ∑ k, _; rw [Fintype.sum_prod_type]; simp_rw [block]
      exact (congrFun₂ marg p q).symm
    obtain ⟨T, hT⟩ := gram_transfer x y eq
    refine ⟨CPTPMap.traceRight∘ₘT, fun a a' b b' ↦ ?_⟩
    change (T.map (envBlock x a a')).traceRight b b' = _
    rw [show T.map (envBlock x a a') = ∑ k, outer (y (a, k)) (y (a', k)) by simp [envBlock, hT]]
    simp only [Matrix.traceRight, Matrix.of_apply, Matrix.sum_apply, outer, vecMulVec_apply,
      Pi.star_apply]
    rw [Finset.sum_comm]; simp_rw [block]
    have flipEntry (k) : W ((a, k), b) ((a', k), b') = W ((a, b), k) ((a', b'), k) :=
      swap ((a, b), k) ((a', b'), k)
    simp_rw [flipEntry]; exact congrFun₂ marg (a, b) (a', b')

private lemma normalized {γ : Type*} [Fintype γ] [DecidableEq γ] (A : M γ) (pos : A.PosSemidef)
    (tr : A.trace = 1) : ∃ ρ : MState γ, ρ.m = A := by
  refine ⟨⟨⟨A, pos.isHermitian⟩, HermitianMat.zero_le_iff.mpr pos, ?_⟩, rfl⟩
  change A.trace.re = 1; rw [tr]; rfl

/-- Physlib stores the output first; put the reference first, as in the source. -/
private abbrev rawChoi {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (Φ : CPTPMap α β) := Φ.choi.submatrix Prod.swap Prod.swap

private lemma raw_trace {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (Φ : CPTPMap α β) : (rawChoi Φ).trace = Fintype.card α := by
  rw [← show Φ.choi.trace = (Fintype.card α : ℂ) by simp]
  unfold rawChoi Matrix.trace; simp only [diag_apply, submatrix_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- **Normalized Choi state.** The reference is the first factor and the output is the second.
The matrix entry indexed by $(a,b),(a',b')$ is $\Phi(|a\rangle\langle a'|)_{bb'}/d_A$.

Source: G. O. Myhr and N. Lütkenhaus, *Spectrum conditions for symmetric extendible states*,
Phys. Rev. A 79 (2009), no. 6, 062307, [DOI](https://doi.org/10.1103/PhysRevA.79.062307), read in
[arXiv:0812.3667v1, p. 9, Eq. (67)](https://arxiv.org/pdf/0812.3667v1#page=9). -/
public def normalizedChoi {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β]
    [DecidableEq β] (Φ : CPTPMap α β) : MState (α × β) :=
  Classical.choose (normalized ((Fintype.card α : ℝ)⁻¹ • rawChoi Φ)
    ((Φ.choi_PSD_of_CPTP.submatrix _).smul (by positivity : 0 ≤ (Fintype.card α : ℝ)⁻¹))
    (by rw [trace_smul, raw_trace]; simp [Complex.real_smul, Fintype.card_ne_zero]))

private lemma norm_matrix {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β]
    [DecidableEq β] (Φ : CPTPMap α β) :
    (normalizedChoi Φ).m = (Fintype.card α : ℝ)⁻¹ • rawChoi Φ := by
  unfold normalizedChoi; exact Classical.choose_spec
    (p := fun ρ : MState (α × β) ↦ ρ.m = (Fintype.card α : ℝ)⁻¹ • rawChoi Φ) _

/-- **Choi state matrix entries.** In reference–output order the matrix entries are those of
Physlib's Choi matrix with the two factors exchanged, divided by the input dimension.

Source: G. O. Myhr and N. Lütkenhaus, *Spectrum conditions for symmetric extendible states*,
Phys. Rev. A 79 (2009), no. 6, 062307, [DOI](https://doi.org/10.1103/PhysRevA.79.062307), read in
[arXiv:0812.3667v1, p. 9, Eq. (67)](https://arxiv.org/pdf/0812.3667v1#page=9). -/
@[simp] public lemma normalizedChoi_apply {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] (Φ : CPTPMap α β) (a a' : α) (b b' : β) :
    (normalizedChoi Φ).m (a, b) (a', b') = (Fintype.card α : ℂ)⁻¹ * Φ.choi (b, a) (b', a') := by
  rw [norm_matrix]; simp [rawChoi, Matrix.smul_apply, Complex.real_smul]

/-- **Symmetric extension on the second factor.** A density state on $A\otimes B\otimes B'$ has
marginal $\rho$ on $A\otimes B$ and is invariant when the two copies of $B$ are exchanged.
The extension need not be pure or supported on the symmetric subspace.

Source: G. O. Myhr and N. Lütkenhaus, *Spectrum conditions for symmetric extendible states*,
Phys. Rev. A 79 (2009), no. 6, 062307, [DOI](https://doi.org/10.1103/PhysRevA.79.062307), read in
[arXiv:0812.3667v1, p. 1](https://arxiv.org/pdf/0812.3667v1#page=1). -/
@[expose] public def HasSymmetricOutputExtension {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ρ : MState (α × β)) : Prop :=
  ∃ ω : MState ((α × β) × β), ω.traceRight = ρ ∧ ∀ a a' b b' c c',
    ω.m ((a, c), b) ((a', c'), b') = ω.m ((a, b), c) ((a', b'), c')

private lemma normalize_ext {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] (Φ : CPTPMap α β) :
    HasSymmetricOutputExtension (normalizedChoi Φ) ↔
    ∃ R : M ((α × β) × β), R.PosSemidef ∧ symmetric R ∧ R.traceRight = rawChoi Φ := by
  let n : ℝ := Fintype.card α
  have hn : 0 < n := by dsimp [n]; positivity
  constructor
  · rintro ⟨ω, h, s⟩
    refine ⟨n • ω.m, ω.psd.smul hn.le, ?_, ?_⟩
    · rintro ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩; exact congrArg (n • ·) (s a a' b b' c c')
    · have marg : ω.m.traceRight = n⁻¹ • rawChoi Φ := (congrArg MState.m h).trans (norm_matrix Φ)
      rw [traceRight_smul, marg, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  · rintro ⟨R, p, s, m⟩
    have tr : R.trace = Fintype.card α := by rw [← traceRight_trace R, m, raw_trace]
    obtain ⟨ω, eq⟩ := normalized (n⁻¹ • R) (p.smul (inv_nonneg.mpr hn.le)) (by
      rw [trace_smul, tr]; simp [n, Complex.real_smul, Fintype.card_ne_zero])
    refine ⟨ω, MState.ext_m ?_, ?_⟩
    · change ω.m.traceRight = _; rw [eq, traceRight_smul, m, norm_matrix]
    · intro a a' b b' c c'; rw [eq]; exact congrArg (n⁻¹ • ·) (s ((a, b), c) ((a', b'), c'))

/-- **Channel of a Stinespring isometry.** An isometry $V:A\to B\otimes E$ sends $X$ to
$VXV^*$. Partial trace over $E$ gives the output and partial trace over $B$ its complement.

Source: G. O. Myhr and N. Lütkenhaus, *Spectrum conditions for symmetric extendible states*,
Phys. Rev. A 79 (2009), no. 6, 062307, [DOI](https://doi.org/10.1103/PhysRevA.79.062307), read in
[arXiv:0812.3667v1, p. 9, before Eq. (67)](https://arxiv.org/pdf/0812.3667v1#page=9),
using the isometry obtained by fixing the initial pure environment of a unitary dilation. -/
@[expose] public def isometryChannel {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq α]
    [DecidableEq γ] (V : Matrix γ α ℂ) (h : Vᴴ * V = 1) : CPTPMap α γ :=
  ofKraus (fun _ : Unit ↦ V) (by simpa using h)

private lemma iso_single {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ]
    (V : Matrix γ α ℂ) (h : Vᴴ * V = 1) (a a' : α) :
    (isometryChannel V h).map (single a a' 1) = outer (V.col a) (V.col a') := by
  change MatrixMap.of_kraus _ _ _ = _; rw [ofK_app]; simp only [Fintype.sum_unique]
  rw [single_eq_single_vecMulVec_single, mul_vecMulVec, vecMulVec_mul, mulVec_single_one]
  congr 1; funext j; simp [vecMul, dotProduct, Pi.single_apply, conjTranspose_apply, col_apply]

/-- **Antidegradability is equivalent to symmetric extendibility of the Choi state.** Fix any
Stinespring isometry $V:A\to B\otimes E$ for the channel $\Phi$. There is a channel $D:E\to B$
with $D\circ\Phi^c=\Phi$ if and only if the normalized Choi state admits an output-side symmetric
extension. Here $\Phi^c$ traces out $B$. No minimality assumption on $V$ is required.

Source: G. O. Myhr and N. Lütkenhaus, *Spectrum conditions for symmetric extendible states*,
Phys. Rev. A 79 (2009), no. 6, 062307, [DOI](https://doi.org/10.1103/PhysRevA.79.062307), read in
[arXiv:0812.3667v1, Lemma 5, pp. 9–10](https://arxiv.org/pdf/0812.3667v1#page=9).
The statement for each specified, possibly nonminimal isometry is proved here. -/
public theorem antidegradable_iff_symmetricOutputExtension {α β ε : Type*} [Fintype α] [Fintype β]
    [Fintype ε] [DecidableEq α] [DecidableEq β] [DecidableEq ε] [Nonempty α] [Nonempty β]
    (Φ : CPTPMap α β) (V : Matrix (β × ε) α ℂ) (iso : Vᴴ * V = 1)
    (rep : CPTPMap.traceRight∘ₘisometryChannel V iso = Φ) :
    (∃ D : CPTPMap ε β, D∘ₘ(CPTPMap.traceLeft∘ₘisometryChannel V iso) = Φ) ↔
      HasSymmetricOutputExtension (normalizedChoi Φ) := by
  let x (p : α × β) (e : ε) := V (p.2, e) p.1
  have j (a a' : α) (b b' : β) : Φ.choi (b, a) (b', a') = gram x (a, b) (a', b') := by
    rw [← rep]; change ((isometryChannel V iso).map (single a a' 1)).traceRight b b' = _
    rw [iso_single]; rfl
  have raw : rawChoi Φ = of (gram x) := by ext ⟨a, b⟩ ⟨a', b'⟩; exact j ..
  have env (a a' : α) : (CPTPMap.traceLeft∘ₘisometryChannel V iso).map (single a a' 1) =
      envBlock x a a' := by
    change ((isometryChannel V iso).map (single a a' 1)).traceLeft = _
    rw [iso_single]; ext e f
    simp [envBlock, x, outer, Matrix.traceLeft, Matrix.sum_apply, vecMulVec_apply]
  rw [normalize_ext, raw, ← extension_iff x]
  constructor
  · rintro ⟨D, h⟩; refine ⟨D, fun a a' b b' ↦ ?_⟩
    rw [← env]; exact (congrFun₂ (congrArg CPTPMap.choi h) (b, a) (b', a')).trans (j ..)
  · rintro ⟨D, h⟩; refine ⟨D, CPTPMap.choi_ext ?_⟩; ext ⟨b, a⟩ ⟨b', a'⟩
    change D.map ((CPTPMap.traceLeft∘ₘisometryChannel V iso).map (single a a' 1)) b b' = _
    rw [env]; exact (h ..).trans (j ..).symm

-- Identify the two marginals of the purification chosen by Physlib with the two marginals of
-- one rectangular isometry. This makes the criterion usable with the library predicate itself.
private lemma canonical {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Inhabited β] (Φ : CPTPMap α β) :
    ∃ (V : Matrix (β × (α × β)) α ℂ) (iso : Vᴴ * V = 1),
      CPTPMap.traceRight∘ₘisometryChannel V iso = Φ ∧
      CPTPMap.traceLeft∘ₘisometryChannel V iso = Φ.complementary := by
  classical
  obtain ⟨U, unit⟩ := Φ.purify_IsUnitary
  let init (a : α) : α × β × β := (a, default, default)
  let V : Matrix (β × (α × β)) α ℂ := of fun p a ↦ U.val (p.2.1, p.2.2, p.1) (init a)
  have iso : Vᴴ * V = 1 := by
    ext a a'; have h := congrFun₂ (mem_unitaryGroup_iff'.mp U.2) (init a) (init a')
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Fintype.sum_prod_type,
      V, of_apply, Matrix.one_apply, init, Prod.mk.injEq, and_true] at h ⊢
    rw [← h, Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
  let prep := CPTPMap.id (dIn := α)⊗ᶜᵖ
    CPTPMap.replacement (dIn := Unit) (MState.pure (Ket.basis (default : β × β)))
  let append : CPTPMap α (α × Unit) := CPTPMap.ofEquiv (Equiv.prodPUnit α).symm
  have prepare (a a') : (prep∘ₘappend).map (single a a' 1) = single (init a) (init a') 1 := by
    ext ⟨i, c⟩ ⟨j, c'⟩; rw [show (prep∘ₘappend).map (single a a' 1) (i, c) (j, c') =
      single a a' (1 : ℂ) i j * (MState.pure (Ket.basis (default : β × β))).m c c' from
      CPTPMap.prep_append_map_entry ..]
    simp [init, MState.pure_apply, Ket.apply, Ket.basis, Matrix.single, Prod.mk.injEq,
      show (default : β × β) = (default, default) from rfl]; grind
  let J := Φ.purify∘ₘprep∘ₘappend
  have pureJ (a a') : J.map (single a a' 1) = outer (U.val.col (init a)) (U.val.col (init a')) := by
    change Φ.purify.map ((prep∘ₘappend).map (single a a' 1)) = _
    rw [prepare, unit]; change U.val * single (init a) (init a') 1 * U.valᴴ = _
    rw [single_eq_single_vecMulVec_single, mul_vecMulVec, vecMulVec_mul, mulVec_single_one]
    congr 1; funext j; simp [vecMul, dotProduct, Pi.single_apply, conjTranspose_apply, col_apply]
  refine ⟨V, iso, CPTPMap.choi_ext ?_, CPTPMap.choi_ext ?_⟩
  · ext ⟨b, a⟩ ⟨b', a'⟩; conv_rhs => rw [Φ.purify_trace]
    change ((isometryChannel V iso).map (single a a' 1)).traceRight b b' =
      (J.map (single a a' 1)).traceLeft.traceLeft b b'
    rw [iso_single, pureJ]
    simp only [Matrix.traceRight, Matrix.traceLeft, of_apply, Fintype.sum_prod_type,
      outer, vecMulVec_apply, col_apply, Pi.star_apply, V]; exact Finset.sum_comm
  · ext ⟨⟨i, c⟩, a⟩ ⟨⟨j, c'⟩, a'⟩
    change ((isometryChannel V iso).map (single a a' 1)).traceLeft (i, c) (j, c') =
      ∑ b, J.map (single a a' 1) (i, c, b) (j, c', b)
    rw [iso_single, pureJ]; rfl

/-- **Antidegradability of a bundled channel.** Physlib's antidegradability predicate holds
exactly when the normalized Choi state has a symmetric extension to two output copies.

Source: G. O. Myhr and N. Lütkenhaus, *Spectrum conditions for symmetric extendible states*,
Phys. Rev. A 79 (2009), no. 6, 062307, [DOI](https://doi.org/10.1103/PhysRevA.79.062307), read in
[arXiv:0812.3667v1, Lemma 5, pp. 9–10](https://arxiv.org/pdf/0812.3667v1#page=9). -/
public theorem isAntidegradable_iff_symmetricOutputExtension {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty α] [Inhabited β] (Φ : CPTPMap α β) :
    Φ.IsAntidegradable ↔ HasSymmetricOutputExtension (normalizedChoi Φ) := by
  obtain ⟨V, h, r, c⟩ := canonical Φ
  change (∃ D : CPTPMap (α × β) β, D∘ₘΦ.complementary = Φ) ↔ _
  rw [← c]; exact antidegradable_iff_symmetricOutputExtension Φ V h r

end SymmetricExtension
end PhyslibExt.QuantumInfo.Channels
