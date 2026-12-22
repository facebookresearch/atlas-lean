/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-!
# The span of a finite Weyl conjugation orbit

Use shift after modulation, so the column at $j$ is supported at $j+a$ and has phase
$\exp(2\pi i bj/d)$. Conjugation cancels the projective phase of the Weyl multiplication law:
each Weyl line then carries an ordinary character of the index group.
-/

namespace Matrix

open scoped Matrix

/-- **Finite Weyl shift after modulation.** In dimension $d>0$, $W_{a,b}$ sends the $j$th
coordinate vector to $\exp(2\pi i bj/d)$ times the $(j+a)$th coordinate vector, with indices
in $\mathbb Z/d\mathbb Z$.

Source: G. M. D'Ariano, P. Lo Presti and P. Perinotti, *Classical randomness in quantum
measurements*, J. Phys. A: Math. Gen. 38 (2005), 5979–5991,
[DOI](https://doi.org/10.1088/0305-4470/38/26/010), read in
[arXiv:quant-ph/0408115v2](https://arxiv.org/pdf/quant-ph/0408115v2#page=6), §V, (20)–(21),
p. 6. The shift-after-modulation convention is defined here in matrix coordinates. -/
@[expose] public noncomputable def weylShiftModulation {d : ℕ} [NeZero d]
    (u : ZMod d × ZMod d) : Matrix (ZMod d) (ZMod d) ℂ := of fun i j =>
  if i = j + u.1 then ZMod.stdAddChar (j * u.2) else 0

namespace WeylOrbit

variable {d : ℕ} [NeZero d]
private abbrev Z (d : ℕ) := ZMod d
private abbrev Idx (d : ℕ) := Z d × Z d
private abbrev Mat (d : ℕ) := Matrix (Z d) (Z d) ℂ
private noncomputable abbrev W (u : Idx d) := weylShiftModulation u
private noncomputable abbrev χ (j : Z d) : ℂ := ZMod.stdAddChar j

private theorem neg_char (x : Z d) : star (χ x) = χ (-x) := by
  exact (Circle.coe_inv_eq_conj (ZMod.toCircle x)).symm.trans
    (congrArg (fun z : Circle => (z : ℂ)) (ZMod.toCircle.map_neg_eq_inv x).symm)

private theorem orth (t : Z d) : ∑ i : Z d, χ (i * t) = if t = 0 then (d : ℂ) else 0 := by
  by_cases h : t = 0
  · subst t; simp [χ]
  · simpa [h] using AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar d)

private theorem left_entry (u : Idx d) (H : Mat d) (i j : Z d) :
    (W u * H) (i + u.1) j = χ (i * u.2) * H i j := by
  simp [Matrix.mul_apply, W, weylShiftModulation, ite_mul]

private theorem right_entry (u : Idx d) (H : Mat d) (i j : Z d) :
    (H * (W u)ᴴ) i (j + u.1) = H i j * χ (-(j * u.2)) := by
  simp [Matrix.mul_apply, W, weylShiftModulation, conjTranspose_apply, neg_char,
    apply_ite, χ]

private noncomputable def action (u : Idx d) : Mat d →ₗ[ℂ] Mat d where
  toFun H := W u * H * (W u)ᴴ
  map_add' A B := by simp [mul_add, add_mul]
  map_smul' c A := by simp

private noncomputable abbrev phase (p u : Idx d) := χ (p.2 * u.1 - p.1 * u.2)

private theorem action_on (p u : Idx d) : action p (W u) = phase p u • W u := by
  ext i j
  obtain ⟨i, rfl⟩ := (Equiv.addRight p.1).surjective i
  obtain ⟨j, rfl⟩ := (Equiv.addRight p.1).surjective j
  change (W p * W u * (W p)ᴴ) (i + p.1) (j + p.1) = phase p u * W u (i + p.1) (j + p.1)
  rw [right_entry, left_entry]
  have he : i + p.1 = j + p.1 + u.1 ↔ i = j + u.1 := by rw [add_right_comm, add_left_inj]
  by_cases h : i = j + u.1
  · have h₁ : W u i j = χ (j * u.2) := ite_eq_left h
    have h₂ : W u (i + p.1) (j + p.1) = χ ((j + p.1) * u.2) := ite_eq_left (he.mpr h)
    rw [h₁, h₂]; simp only [phase, χ, ← AddChar.map_add_eq_mul]; congr 1; rw [h]; ring
  · simp [W, weylShiftModulation, he, h]

private noncomputable def amplitude (u : Idx d) : Mat d →ₗ[ℂ] ℂ where
  toFun H := ((W u)ᴴ * H).trace
  map_add' A B := by simp [mul_add]
  map_smul' c A := by simp

private theorem amplitude_entry (u : Idx d) (H : Mat d) :
    amplitude u H = ∑ j, χ (-(j * u.2)) * H (j + u.1) j := by
  change (∑ j, ∑ k, star (W u k j) * H k j) = _
  apply Finset.sum_congr rfl; intro j _
  simp only [W, weylShiftModulation, of_apply, apply_ite star, star_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_char]

private theorem orthW (u v : Idx d) : amplitude u (W v) = if u = v then (d : ℂ) else 0 := by
  rcases u with ⟨a, b⟩; rcases v with ⟨c, e⟩; rw [amplitude_entry]
  by_cases ha : a = c
  · subst c
    simp only [W, weylShiftModulation, of_apply, ite_true, Prod.mk.injEq, true_and]
    have hexp (j : Z d) : -(j * b) + j * e = j * (e - b) := by ring
    simp_rw [χ, ← AddChar.map_add_eq_mul, hexp]
    simpa [sub_eq_zero, eq_comm] using orth (e - b)
  · simp [W, weylShiftModulation, ha]

private theorem synth_coeff (c : Idx d → ℂ) (u : Idx d) :
    amplitude u (∑ v, c v • W v) = c u * (d : ℂ) := by
  simp [map_sum, orthW, smul_eq_mul, mul_ite]

private theorem independent : LinearIndependent ℂ (W (d := d)) := by
  apply Fintype.linearIndependent_iff.mpr; intro c hc u
  have h := synth_coeff c u; rw [hc, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (NeZero.ne _)

private noncomputable def basis (d : ℕ) [NeZero d] : Module.Basis (Idx d) ℂ (Mat d) :=
  basisOfLinearIndependentOfCardEqFinrank' W independent (by
    simp [Idx, Mat, Module.finrank_matrix])

private theorem expansion (H : Mat d) : H = ∑ u, (amplitude u H / d) • W u := by
  let b := basis d
  have hb (u : Idx d) : b u = W u := by simp [b, basis]
  have he := b.sum_repr H; simp_rw [hb] at he
  have hcoeff (u) : amplitude u H / d = b.repr H u := by
    rw [← he, synth_coeff, mul_div_cancel_right₀ _ (NeZero.ne _), he]
  simpa only [hcoeff] using he.symm

-- Orthogonality in both phase-space coordinates; no primeness of d is used.
private theorem phase_sum (u v : Idx d) :
    (∑ p : Idx d, phase (-p) u * phase p v) = if u = v then (d : ℂ) ^ 2 else 0 := by
  rcases u with ⟨a, b⟩; rcases v with ⟨c, e⟩
  rw [Fintype.sum_prod_type]
  have h (x y : Z d) : phase (-(x, y)) (a, b) * phase (x, y) (c, e) =
      χ (x * (b - e)) * χ (y * (c - a)) := by
    change χ ((-y) * a - (-x) * b) * χ (y * c - x * e) = _
    simp only [χ, ← AddChar.map_add_eq_mul]; congr 1; ring
  simp_rw [h, ← Finset.mul_sum]; rw [← Finset.sum_mul, orth, orth]
  by_cases h₁ : a = c <;> by_cases h₂ : b = e <;> simp_all [sub_eq_zero, eq_comm, pow_two]

private theorem isolate (H : Mat d) (u : Idx d) :
    (∑ p : Idx d, phase (-p) u • action p H) = ((d : ℂ) ^ 2 * (amplitude u H / d)) • W u := by
  calc
    _ = ∑ p : Idx d, ∑ v : Idx d, (phase (-p) u * phase p v) • ((amplitude v H / d) • W v) := by
      apply Finset.sum_congr rfl; intro p _
      conv_lhs => rw [expansion H, map_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl; intro v _
      rw [map_smul, action_on, mul_smul]; simp only [smul_comm (amplitude v H / d) (phase p v)]
    _ = _ := by
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul, phase_sum]
      simp [ite_smul, mul_smul]

private noncomputable abbrev Orbit (H : Mat d) :=
  Submodule.span ℂ (Set.range fun p : Idx d => action p H)
private abbrev Support (H : Mat d) := {u : Idx d // amplitude u H ≠ 0}
private noncomputable abbrev Active (H : Mat d) :=
  Submodule.span ℂ (Set.range fun u : Support H => W u.val)

private theorem span_eq (H : Mat d) : Orbit H = Active H := by
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨p, rfl⟩
    have he := congrArg (action p) (expansion H)
    change action p H ∈ Active H
    rw [map_sum] at he; rw [he]
    apply Submodule.sum_mem; intro v _
    rw [map_smul, action_on]; by_cases h : amplitude v H = 0
    · simp [h]
    · exact (Active H).smul_mem _ ((Active H).smul_mem _
        (Submodule.subset_span ⟨⟨v, h⟩, rfl⟩))
  · rintro _ ⟨u, rfl⟩
    have mem : (∑ p : Idx d, phase (-p) u.val • action p H) ∈ Orbit H :=
      Submodule.sum_mem _ fun p _ => (Orbit H).smul_mem _ (Submodule.subset_span ⟨p, rfl⟩)
    rw [isolate] at mem
    have h : (d : ℂ) ^ 2 * (amplitude u.val H / d) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (NeZero.ne _)) (div_ne_zero u.prop (NeZero.ne _))
    change W u.val ∈ Orbit H
    exact (Submodule.smul_mem_iff _ h).mp mem

private theorem full_iff (H : Mat d) : Orbit H = ⊤ ↔ ∀ u, amplitude u H ≠ 0 := by
  rw [span_eq]; constructor
  · intro hall u hu
    have hker : Active H ≤ LinearMap.ker (amplitude u) := by
      apply Submodule.span_le.mpr; rintro _ ⟨v, rfl⟩
      have hne : u ≠ v.val := fun h => v.prop (h ▸ hu)
      simp [LinearMap.mem_ker, orthW, hne]
    have hw : W u ∈ Active H := by rw [hall]; trivial
    have h := LinearMap.mem_ker.mp (hker hw)
    simp [orthW, NeZero.ne (d : ℂ)] at h
  · intro hall
    have he : Set.range (fun u : Support H => W u.val) = Set.range (W (d := d)) := by
      ext x; constructor
      · rintro ⟨u, rfl⟩; exact ⟨u.val, rfl⟩
      · rintro ⟨u, rfl⟩; exact ⟨⟨u, hall u⟩, rfl⟩
    change Submodule.span ℂ _ = ⊤; rw [he]
    exact independent.span_eq_top_of_card_eq_finrank' (by simp [Idx, Module.finrank_matrix])

end WeylOrbit

open WeylOrbit Module

/-- **Weyl conjugation acts by symplectic characters.** With the shift-after-modulation
convention, conjugation by $W_{a,b}$ multiplies $W_{r,s}$ by $\exp(2\pi i(br-as)/d)$.
For fixed $(r,s)$ this phase is multiplicative under addition of $(a,b)$: the projective
phase attached to Weyl multiplication cancels in conjugation. Each Weyl matrix is unitary.

Source: G. M. D'Ariano, P. Lo Presti and P. Perinotti, *Classical randomness in quantum
measurements*, J. Phys. A: Math. Gen. 38 (2005), 5979–5991,
[DOI](https://doi.org/10.1088/0305-4470/38/26/010), read in
[arXiv:quant-ph/0408115v2](https://arxiv.org/pdf/quant-ph/0408115v2#page=6), §V, (20)–(21)
and (24)–(27), p. 6. The character is written here for conjugation of $W_{r,s}$, not its adjoint. -/
public theorem weylShiftModulation_conjugate_character {d : ℕ} [NeZero d] (u : ZMod d × ZMod d) :
    let c := fun p : ZMod d × ZMod d => ZMod.stdAddChar (p.2 * u.1 - p.1 * u.2)
    (∀ p, weylShiftModulation p * weylShiftModulation u * (weylShiftModulation p)ᴴ =
      c p • weylShiftModulation u) ∧ (∀ p q, c (p + q) = c p * c q) ∧
      weylShiftModulation u * (weylShiftModulation u)ᴴ = 1 ∧
      (weylShiftModulation u)ᴴ * weylShiftModulation u = 1 := by
  refine ⟨fun p => action_on p u, fun p q => ?_, ?_⟩
  · dsimp only; rw [← AddChar.map_add_eq_mul]; congr 1
    change (p.2 + q.2) * u.1 - (p.1 + q.1) * u.2 = _; ring
  · have hI : W (0 : Idx d) = (1 : Mat d) := by
      ext i j; change _ = (1 : Matrix (ZMod d) (ZMod d) ℂ) i j
      rw [Matrix.one_apply]; simp [W, weylShiftModulation]
    have h := action_on u (0 : Idx d)
    change W u * W 0 * (W u)ᴴ = phase u 0 • W 0 at h
    rw [hI, mul_one, show phase u 0 = 1 by simp [phase, χ], one_smul] at h
    exact ⟨h, mul_eq_one_comm.mp h⟩

/-- **Span and dimension of the Weyl conjugation orbit.** Let $H$ be an arbitrary complex
$d\times d$ matrix with $d\ge1$. The complex span of its conjugates $W_pHW_p^*$ is exactly the
span of those Weyl matrices $W_u$ with $\operatorname{tr}(W_u^*H)\ne0$. Its dimension is the
number of these nonzero coefficients. No positivity or rank hypothesis is needed.

Source: G. M. D'Ariano, P. Lo Presti and P. Perinotti, *Classical randomness in quantum
measurements*, J. Phys. A: Math. Gen. 38 (2005), 5979–5991,
[DOI](https://doi.org/10.1088/0305-4470/38/26/010), read in
[arXiv:quant-ph/0408115v2](https://arxiv.org/pdf/quant-ph/0408115v2#page=6), §V, (22)–(28),
p. 6. The authors diagonalize the measurement frame operator for a pure seed. The exact span
and dimension for an arbitrary matrix are derived here. -/
public theorem span_weyl_conjugates_eq_support {d : ℕ} [NeZero d] (H : Matrix (ZMod d) (ZMod d) ℂ) :
    let W := weylShiftModulation (d := d)
    let S := {u : ZMod d × ZMod d // ((W u)ᴴ * H).trace ≠ 0}
    let V := Submodule.span ℂ (Set.range fun p => W p * H * (W p)ᴴ)
    V = Submodule.span ℂ (Set.range fun u : S => W u.val) ∧ finrank ℂ V = Nat.card S := by
  classical
  refine ⟨span_eq H, ?_⟩
  change finrank ℂ (Orbit H) = Nat.card (Support H)
  rw [span_eq, Nat.card_eq_fintype_card]
  exact finrank_span_eq_card (independent.comp _ Subtype.val_injective)

/-- **Completeness criterion for a Weyl orbit.** The conjugates of a complex matrix $H$ by the
$d^2$ Weyl matrices span the whole matrix space precisely when every $\operatorname{tr}(W_u^*H)$
is nonzero. For a pure-state seed this is the spanning criterion for informational completeness;
scaling each outcome by $1/d$ does not change the span.

Source: G. M. D'Ariano, P. Lo Presti and P. Perinotti, *Classical randomness in quantum
measurements*, J. Phys. A: Math. Gen. 38 (2005), 5979–5991,
[DOI](https://doi.org/10.1088/0305-4470/38/26/010), read in
[arXiv:quant-ph/0408115v2](https://arxiv.org/pdf/quant-ph/0408115v2#page=6), §V, (22)–(28),
p. 6. They give the nonvanishing criterion for a pure-state seed. The arbitrary-matrix version
is derived here. -/
public theorem span_weyl_conjugates_eq_top_iff {d : ℕ} [NeZero d] (H : Matrix (ZMod d) (ZMod d) ℂ) :
    let W := weylShiftModulation (d := d)
    Submodule.span ℂ (Set.range fun p => W p * H * (W p)ᴴ) = ⊤ ↔ ∀ u, ((W u)ᴴ * H).trace ≠ 0 :=
  full_iff H

end Matrix
