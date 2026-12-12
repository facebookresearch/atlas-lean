/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Topology.Order.LocalExtr
public import PhyslibExt.Chemistry.Symmetry.GroupRepresentations

/-! # Jahn–Teller symmetry-breaking theorem for nonlinear molecules -/

@[expose] public section

namespace WantedExt.Chemistry.PotentialEnergySurfaces

open Filter Topology Asymptotics Matrix Chemistry.Symmetry

/-- A displacement `q` of the `K` nuclei is internal at the configuration `R₀` (with masses `m`):
it is orthogonal, for the Euclidean dot product on `(ℝ³)^K`, to the rigid translations and to the
linearized rigid rotations about the centre of mass. These displacements form the internal mode
space `Q`, canonically isomorphic to the quotient `InternalModeSpace m R₀`. -/
def IsInternalDisplacement {K : ℕ} (m : Fin K → ℝ) (R₀ q : Fin K → Fin 3 → ℝ) : Prop :=
  ∀ w ∈ translationSubspace K ⊔ rotationSubspace m R₀, ∑ i, q i ⬝ᵥ w i = 0

/-- The sum `Q_ns` of the non-totally-symmetric isotypic components of a representation `ρ` of a
finite group: the kernel of the group sum `∑_g ρ(g)` (equivalently of the averaging projector
onto the invariant, totally symmetric part `Q₀`). -/
def nonTotallySymmetricPart {G : Type*} [Group G] [Fintype G] {X : Type*} [AddCommGroup X]
    [Module ℝ X] (ρ : Representation ℝ G X) : Submodule ℝ X :=
  LinearMap.ker (∑ g, ρ g)

/-- The data and hypotheses of the Jahn–Teller theorem.

Nuclear part: `K` nuclei with species labels `Z`, positive masses `m` (equal for identical
species), distinct positions `R₀ : Fin K → ℝ³` not all on one line. The point group `G` is a
finite group embedded in `O(3)` by `R`, permuting the nuclei by `π` (preserving species) with
`R g (R₀ i - c) = R₀ (π g i) - c` (`c` the centre of mass); `G` is the full stabilizer of `R₀`
up to permutations of identical nuclei (`full`).

Electronic part: a real Hilbert space `ℋ`, an orthogonal representation `U` of `G`, and a real
spin-free electronic Hamiltonian `He R`, modelled as bounded self-adjoint operators (a special
case of a holomorphic family of type (A) with domain `ℋ`), equivariant:
`He(g R) U(g) = U(g) He(R)` where `g (R₀ + u) = R₀ + D_g u` with `D` the Cartesian displacement
representation. For every displacement `q`, `t ↦ He(R₀ + t q)` is real-analytic at `0` with
derivative `Vc q`, linear in `q`. `E₀` is an eigenvalue of `He R₀` isolated in the spectrum by
the closed window `[E₀ - ε, E₀ + ε]` (no other spectrum in it, endpoints included, so for
small displacements only the eigenvalues splitting from `E₀` enter the open window
`(E₀ - ε, E₀ + ε)` used by `lowestSheet`),
with eigenspace `W` of finite dimension `d ≥ 2`, irreducible as a
real representation `Γ` of `G` (no Kramers degeneracy: the Hamiltonian is real and spin-free). -/
structure JahnTellerSetting (K : ℕ) (G : Type*) [Group G] (ℋ : Type*)
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] where
  /-- The point group acting on Cartesian coordinates. -/
  R : G →* Matrix.orthogonalGroup (Fin 3) ℝ
  /-- The permutation of the nuclei induced by each symmetry operation. -/
  π : G →* Equiv.Perm (Fin K)
  /-- Nuclear species labels. -/
  Z : Fin K → ℕ
  /-- Nuclear masses. -/
  m : Fin K → ℝ
  /-- The symmetric reference configuration. -/
  R₀ : Fin K → Fin 3 → ℝ
  mass_pos : ∀ i, 0 < m i
  mass_species : ∀ i j, Z i = Z j → m i = m j
  positions_injective : Function.Injective R₀
  not_collinear : ¬ Collinear ℝ (Set.range R₀)
  faithful : Function.Injective R
  perm_species : ∀ g i, Z (π g i) = Z i
  compat : ∀ g i, (R g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (R₀ i - centreOfMass m R₀) =
    R₀ (π g i) - centreOfMass m R₀
  full : ∀ (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (σ : Equiv.Perm (Fin K)),
    (∀ i, Z (σ i) = Z i) →
    (∀ i, (Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (R₀ i - centreOfMass m R₀) =
      R₀ (σ i) - centreOfMass m R₀) →
    ∃ g, R g = Q ∧ π g = σ
  /-- The orthogonal representation of the point group on the electronic Hilbert space. -/
  U : G →* (ℋ ≃ₗᵢ[ℝ] ℋ)
  /-- The electronic Hamiltonian as a function of the nuclear configuration. -/
  He : (Fin K → Fin 3 → ℝ) → (ℋ →L[ℝ] ℋ)
  selfAdjoint : ∀ Rc, IsSelfAdjoint (He Rc)
  equivariant : ∀ (g : G) (u : Fin K → Fin 3 → ℝ) (ψ : ℋ),
    He (R₀ + displacementRepresentation R π g u) (U g ψ) = U g (He (R₀ + u) ψ)
  /-- The first-order vibronic coupling operator `V(q)`. -/
  Vc : (Fin K → Fin 3 → ℝ) →ₗ[ℝ] (ℋ →L[ℝ] ℋ)
  analytic : ∀ q, AnalyticAt ℝ (fun t : ℝ => He (R₀ + t • q)) 0
  hasDerivAt : ∀ q, HasDerivAt (fun t : ℝ => He (R₀ + t • q)) (Vc q) 0
  /-- The degenerate electronic level. -/
  E₀ : ℝ
  /-- The half-width of a spectral window isolating `E₀`. -/
  ε : ℝ
  ε_pos : 0 < ε
  isolated : spectrum ℝ (He R₀) ∩ Set.Icc (E₀ - ε) (E₀ + ε) = {E₀}
  /-- The eigenspace of `E₀`. -/
  W : Submodule ℝ ℋ
  W_eq : W = Module.End.eigenspace (He R₀ : ℋ →ₗ[ℝ] ℋ) E₀
  W_finiteDimensional : FiniteDimensional ℝ W
  two_le_finrank : 2 ≤ Module.finrank ℝ W
  irreducible : ∀ W' : Submodule ℝ ℋ, W' ≤ W → (∀ g, ∀ w ∈ W', U g w ∈ W') →
    W' = ⊥ ∨ W' = W

/-- The internal-mode representation `Γ_int` of the point group of a Jahn–Teller setting. -/
noncomputable def JahnTellerSetting.internalRep {K : ℕ} {G : Type*} [Group G] {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    (D : JahnTellerSetting K G ℋ) :
    Representation ℝ G (InternalModeSpace D.m D.R₀) :=
  internalModeRepresentation D.R D.π D.m D.R₀ D.compat

/-- The lowest adiabatic sheet emanating from `E₀`: the infimum of the spectrum of `He R` in the
isolating window `(E₀ - ε, E₀ + ε)`. -/
noncomputable def JahnTellerSetting.lowestSheet {K : ℕ} {G : Type*} [Group G] {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    (D : JahnTellerSetting K G ℋ)
    (Rc : Fin K → Fin 3 → ℝ) : ℝ :=
  sInf (spectrum ℝ (D.He Rc) ∩ Set.Ioo (D.E₀ - D.ε) (D.E₀ + D.ε))

/-- The smallest eigenvalue `μ_min(q)` of the linear vibronic coupling `L(q) = P_W V(q) P_W` on
`W`: the minimum of `⟪V(q) w, w⟫` over unit vectors `w ∈ W`. -/
noncomputable def JahnTellerSetting.couplingMin {K : ℕ} {G : Type*} [Group G] {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    (D : JahnTellerSetting K G ℋ)
    (q : Fin K → Fin 3 → ℝ) : ℝ :=
  sInf ((fun w => inner ℝ (D.Vc q w) w) '' {w | w ∈ D.W ∧ ‖w‖ = 1})

/-- The largest eigenvalue `μ_max(q)` of the linear vibronic coupling `L(q)` on `W`. -/
noncomputable def JahnTellerSetting.couplingMax {K : ℕ} {G : Type*} [Group G] {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    (D : JahnTellerSetting K G ℋ)
    (q : Fin K → Fin 3 → ℝ) : ℝ :=
  sSup ((fun w => inner ℝ (D.Vc q w) w) '' {w | w ∈ D.W ∧ ‖w‖ = 1})

/-- Part 1 (linear coupling). In a Jahn–Teller setting, the linear vibronic coupling
`L(q) = P_W V(q) P_W` (encoded by its matrix elements `⟪V(q) w, w'⟫`, `w, w' ∈ W`) is
`G`-equivariant, `L(D_g q) = U(g) L(q) U(g)⁻¹`; every `G`-invariant symmetric operator on `W` is a
multiple of the identity (Schur's lemma over `ℝ`); hence `L(q)` is scalar for internal `q` in
the totally symmetric part `Q₀` and traceless for internal `q` in the non-totally-symmetric part
`Q_ns`.

Sources: H. A. Jahn and E. Teller, *Stability of polyatomic molecules in degenerate electronic
states - I—Orbital degeneracy*, Proceedings of the Royal Society of London. Series A 161 (1937)
220–235, <https://doi.org/10.1098/rspa.1937.0142>. -/
public theorem_wanted jahnTeller_linear_coupling {K : ℕ} {G : Type*} [Group G] [Fintype G]
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    (D : JahnTellerSetting K G ℋ) :
    (∀ (g : G) (u : Fin K → Fin 3 → ℝ), ∀ w ∈ D.W, ∀ w' ∈ D.W,
      inner ℝ (D.Vc (displacementRepresentation D.R D.π g u) (D.U g w)) (D.U g w') =
        inner ℝ (D.Vc u w) w') ∧
    (∀ T : ℋ →L[ℝ] ℋ, (∀ w ∈ D.W, T w ∈ D.W) →
      (∀ w ∈ D.W, ∀ w' ∈ D.W, inner ℝ (T w) w' = inner ℝ w (T w')) →
      (∀ g : G, ∀ w ∈ D.W, T (D.U g w) = D.U g (T w)) →
      ∃ c : ℝ, ∀ w ∈ D.W, T w = c • w) ∧
    (∀ q : Fin K → Fin 3 → ℝ, IsInternalDisplacement D.m D.R₀ q →
      (∀ g : G, D.internalRep g (Submodule.Quotient.mk q) = Submodule.Quotient.mk q) →
      ∃ c : ℝ, ∀ w ∈ D.W, ∀ w' ∈ D.W, inner ℝ (D.Vc q w) w' = c * inner ℝ w w') ∧
    ∀ q : Fin K → Fin 3 → ℝ, IsInternalDisplacement D.m D.R₀ q →
      (Submodule.Quotient.mk q : InternalModeSpace D.m D.R₀) ∈
        nonTotallySymmetricPart D.internalRep →
      ∀ b : OrthonormalBasis (Fin (Module.finrank ℝ D.W)) ℝ D.W,
        ∑ i, inner ℝ (D.Vc q (b i : ℋ)) (b i : ℋ) = 0

/-- Part 2 (Jahn–Teller). In every Jahn–Teller setting (nonlinear configuration, point group
`G`, degenerate real irreducible level `W` of dimension at least `2`), symmetry never forces the
linear coupling to the non-totally-symmetric modes to vanish: there is a `G`-equivariant linear
map `Φ` from the internal mode space to operators that preserve `W`, are symmetric and traceless
on `W` (`Sym₀(W)`), and is nonzero on `Q_ns`. Equivalently, the representation `[Γ²] - A` on
traceless symmetric operators on `W` shares an irreducible constituent with `Γ_int`.

Sources: H. A. Jahn and E. Teller, *Stability of polyatomic molecules in degenerate electronic
states - I—Orbital degeneracy*, Proceedings of the Royal Society of London. Series A 161 (1937)
220–235, <https://doi.org/10.1098/rspa.1937.0142>. -/
public theorem_wanted jahnTeller_symmetry_allows_coupling {K : ℕ} {G : Type*} [Group G] [Fintype G]
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    (D : JahnTellerSetting K G ℋ) :
    ∃ Φ : InternalModeSpace D.m D.R₀ →ₗ[ℝ] (ℋ →ₗ[ℝ] ℋ),
      (∀ x, ∀ w ∈ D.W, Φ x w ∈ D.W) ∧
      (∀ x, ∀ w ∈ D.W, ∀ w' ∈ D.W, inner ℝ (Φ x w) w' = inner ℝ w (Φ x w')) ∧
      (∀ x, ∀ b : OrthonormalBasis (Fin (Module.finrank ℝ D.W)) ℝ D.W,
        ∑ i, inner ℝ (Φ x (b i : ℋ)) (b i : ℋ) = 0) ∧
      (∀ (g : G) x, ∀ w ∈ D.W, Φ (D.internalRep g x) (D.U g w) = D.U g (Φ x w)) ∧
      ∃ x ∈ nonTotallySymmetricPart D.internalRep, ∃ w ∈ D.W, Φ x w ≠ 0

/-- Part 3 (instability). In a Jahn–Teller setting, let `q` be an internal displacement in the
non-totally-symmetric part `Q_ns` with `L(q) ≠ 0`. Then `μ_min(q) < 0 < μ_max(q)`; the lowest
sheet `E₋` near `E₀` satisfies `E₋(R₀ + t q) = E₀ + t μ_min(q) + o(t)` as `t → 0⁺` and
`E₋(R₀ + t q) = E₀ + t μ_max(q) + o(t)` as `t → 0⁻`; `E₋(R₀) = E₀`; `R₀` is not a local minimum
of the lowest sheet, which is not differentiable at `R₀` along `q` and decreases strictly along
both `q` and `-q`: `E₋(R₀ ± t q) < E₋(R₀) = E₀` for `0 < t < δ`. The electronic Hamiltonian is
the bounded self-adjoint specialization of a type (A) family recorded in `JahnTellerSetting`.
Linear configurations (Renner–Teller) and Kramers doublets are not covered.

Sources: H. A. Jahn and E. Teller, *Stability of polyatomic molecules in degenerate electronic
states - I—Orbital degeneracy*, Proceedings of the Royal Society of London. Series A 161 (1937)
220–235, <https://doi.org/10.1098/rspa.1937.0142>. -/
public theorem_wanted jahnTeller_instability {K : ℕ} {G : Type*} [Group G] [Fintype G]
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    (D : JahnTellerSetting K G ℋ)
    (q : Fin K → Fin 3 → ℝ) (hq : IsInternalDisplacement D.m D.R₀ q)
    (hns : (Submodule.Quotient.mk q : InternalModeSpace D.m D.R₀) ∈
      nonTotallySymmetricPart D.internalRep)
    (hL : ∃ w ∈ D.W, ∃ w' ∈ D.W, inner ℝ (D.Vc q w) w' ≠ 0) :
    D.couplingMin q < 0 ∧ 0 < D.couplingMax q ∧
    (fun t : ℝ => D.lowestSheet (D.R₀ + t • q) - (D.E₀ + t * D.couplingMin q))
      =o[𝓝[>] 0] (fun t : ℝ => t) ∧
    (fun t : ℝ => D.lowestSheet (D.R₀ + t • q) - (D.E₀ + t * D.couplingMax q))
      =o[𝓝[<] 0] (fun t : ℝ => t) ∧
    D.lowestSheet D.R₀ = D.E₀ ∧
    ¬ IsLocalMin D.lowestSheet D.R₀ ∧
    ¬ DifferentiableAt ℝ (fun t : ℝ => D.lowestSheet (D.R₀ + t • q)) 0 ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      D.lowestSheet (D.R₀ + t • q) < D.E₀ ∧ D.lowestSheet (D.R₀ - t • q) < D.E₀

end WantedExt.Chemistry.PotentialEnergySurfaces
