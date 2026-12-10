/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.Contraction
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Synchronization of quorum-sensing networks through contraction

Nodes of a network, such as bacteria, with states `xᵢ ∈ E`, do not interact directly but through
a shared medium, such as the concentration of an autoinducer, with state `z ∈ D` and its own
dynamics: `ẋᵢ = f(xᵢ, z, t)` and `ż = g(z, Ψ(x₁, …, x_N), t)` (`IsQuorumNetworkSolution`). The
networks with node types (`IsTypedQuorumNetworkSolution`) and with one medium per group of nodes,
coupled to the media of neighbouring groups (`IsGroupQuorumNetworkSolution`), are variants.

## Main results

* `quorumSensing_synchronization`: if the node dynamics `x ↦ f(x, v(t), t)` is contracting,
  uniformly in the input `v` (`MathlibExt.Analysis.ODE.Contraction.IsContractingSystemWith`), then
  all nodes converge exponentially to each other, whatever the medium dynamics; with local media,
  nodes of the same group do. With node types, if the dynamics of each type is contracting for
  every input (`MathlibExt.Analysis.ODE.Contraction.IsContractingSystem`, with constants that may
  depend on the input), nodes of the same type converge exponentially to each other.

## Implementation notes

* The proof is partial contraction: every node `xᵢ` of a group is a solution of the virtual
  system `ẏ = f(y, z(t), t)`, in which the actual medium trajectory `z` is an exogenous input, and
  two solutions of a contracting system converge to each other exponentially.
* All node states lie in one space `E`. In the source, nodes of different types or groups may have
  state spaces of different dimensions.
* Each group `p` of the network with local media has its own coupling `Ψ_p`, applied to the states
  of its nodes; the source applies one coupling `Ψ` to the stack `X_p` of each group's states. The
  medium equations are part of the networks, but the conclusions hold whatever they are.
* The source's Theorem 6 also claims convergence between nodes of different groups of the network
  (12), under further hypotheses. That fails: two isolated one-node groups with
  `f(x, z, t) = -x + z`, `g(z, v, t) = -z + v` and `Ψ(x) = 3x² / (1 + x²)` have equilibria
  `(0, 0)` and `(a, a)`, `a = (3 + √5) / 2`, so the result states convergence within each group
  only. The test module checks this example.

## References

* G. Russo and J.-J. E. Slotine, "Global convergence of quorum-sensing networks", Phys. Rev. E 82
  (2010), 041919; numbering of arXiv:1003.5704v2 (the version read): §2.2 (partial contraction),
  §3.1 (network (7) and Theorem 4), §3.2 (network (10) and Theorem 5) and §3.3 (network (12) and
  Theorem 6).
-/

@[expose] public section

open Set Filter Topology MathlibExt.Analysis.ODE.Contraction

namespace Domains.Biology.Dynamics.QuorumSensingSynchronization

universe u

variable {ι : Type*} {E D P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

/-! ### The networks -/

/-- **Quorum-sensing network.** Nodes $i \in \iota$ with states $x_i(t) \in E$ that do not
interact directly but through a shared medium with state $z(t) \in D$: on $[0, \infty)$, every
node solves $\dot x_i = f(x_i, z, t)$ and the medium solves $\dot z = g(z, \Psi(x_1, \dots), t)$,
each with its derivative within $[0, \infty)$.

Source: introduced here, for the network (7) of G. Russo and J.-J. E. Slotine, "Global
convergence of quorum-sensing networks", Phys. Rev. E 82 (2010), 041919; numbering of
arXiv:1003.5704v2 (the version read), §3.1, which is stated there for $N$ nodes with states in
$\mathbb{R}^n$, a medium in $\mathbb{R}^d$, smooth $f$ and $g$, and a coupling
$\Psi : \mathbb{R}^{Nn} \to \mathbb{R}^d$. -/
def IsQuorumNetworkSolution (f : E → D → ℝ → E) (g : D → P → ℝ → D) (Ψ : (ι → E) → P)
    (x : ι → ℝ → E) (z : ℝ → D) : Prop :=
  (∀ i t, 0 ≤ t → HasDerivWithinAt (x i) (f (x i t) (z t) t) (Ici 0) t) ∧
    ∀ t, 0 ≤ t → HasDerivWithinAt z (g (z t) (Ψ fun i => x i t) t) (Ici 0) t

/-- **Quorum-sensing network with node types.** Nodes $i \in \iota$ of types $\gamma(i)$ with
states $x_i(t) \in E$ and a shared medium with state $z(t) \in D$: on $[0, \infty)$, every node
solves $\dot x_i = f_{\gamma(i)}(x_i, z, t)$ and the medium solves
$\dot z = g(z, \Psi(x_1, \dots), t)$, each with its derivative within $[0, \infty)$.

Source: introduced here, for the network (10) of G. Russo and J.-J. E. Slotine, "Global
convergence of quorum-sensing networks", Phys. Rev. E 82 (2010), 041919; numbering of
arXiv:1003.5704v2 (the version read), §3.2, which is stated there for $N$ nodes of $s$ types
with states in $\mathbb{R}^{n_{\gamma(i)}}$, a medium in $\mathbb{R}^d$, smooth $f_\gamma$ and
$g$, and a coupling $\Psi$ into $\mathbb{R}^d$. -/
def IsTypedQuorumNetworkSolution {T : Type*} (γ : ι → T) (f : T → E → D → ℝ → E)
    (g : D → P → ℝ → D) (Ψ : (ι → E) → P) (x : ι → ℝ → E) (z : ℝ → D) : Prop :=
  (∀ i t, 0 ≤ t → HasDerivWithinAt (x i) (f (γ i) (x i t) (z t) t) (Ici 0) t) ∧
    ∀ t, 0 ≤ t → HasDerivWithinAt z (g (z t) (Ψ fun i => x i t) t) (Ici 0) t

/-- **Quorum-sensing network with local media.** Nodes $i \in \iota$ in groups
$\mathrm{grp}(i)$ with states $x_i(t) \in E$, and one medium per group $p$ with state
$z_p(t) \in D$, coupled to the media of the neighbouring groups $N_p$: on $[0, \infty)$, every
node solves $\dot x_i = f_p(x_i, z_p, t)$ for its group $p$, and every medium solves
$\dot z_p = g_p(z_p, \Psi_p(X_p), t) + \sum_{j \in N_p} (\varphi_p(z_j) - \varphi_p(z_p))$,
where $X_p$ collects the states of the nodes of group $p$, each with its derivative within
$[0, \infty)$.

Source: introduced here, for the network (12) of G. Russo and J.-J. E. Slotine, "Global
convergence of quorum-sensing networks", Phys. Rev. E 82 (2010), 041919; numbering of
arXiv:1003.5704v2 (the version read), §3.3, which is stated there for $s$ groups of nodes with
states in a space of each group's dimension, media in $\mathbb{R}^d$, one coupling $\Psi$
applied to the stack $X_p$ of each group's states, continuous couplings
$\varphi_p : \mathbb{R}^d \to \mathbb{R}^d$ with diagonal Jacobians whose entries are
nonnegative and bounded, and bounded partial derivatives $\partial f_p / \partial z$. -/
def IsGroupQuorumNetworkSolution {G : Type*} (grp : ι → G) (f : G → E → D → ℝ → E)
    (g : G → D → P → ℝ → D) (Ψ : ∀ p : G, ({i // grp i = p} → E) → P) (N : G → Finset G)
    (φ : G → D → D) (x : ι → ℝ → E) (z : G → ℝ → D) : Prop :=
  (∀ i t, 0 ≤ t → HasDerivWithinAt (x i) (f (grp i) (x i t) (z (grp i) t) t) (Ici 0) t) ∧
    ∀ p t, 0 ≤ t → HasDerivWithinAt (z p)
      (g p (z p t) (Ψ p fun i => x i t) t + ∑ j ∈ N p, (φ p (z j t) - φ p (z p t))) (Ici 0) t

/-! ### Synchronization -/

-- Two solutions of a contracting system converge to each other exponentially.
private theorem converge_of_isContractingSystemWith {F : E → ℝ → E} {c K : ℝ}
    (hF : IsContractingSystemWith F c K) (hc : 0 < c) {x y : ℝ → E} (hx : IsSolutionFrom F 0 x)
    (hy : IsSolutionFrom F 0 y) :
    (∀ t, 0 ≤ t → ‖x t - y t‖ ≤ K * Real.exp (-(c * t)) * ‖x 0 - y 0‖) ∧
      Tendsto (fun t => ‖x t - y t‖) atTop (𝓝 0) := by
  refine ⟨hF x y hx hy, ?_⟩
  have hexp : Tendsto (fun t : ℝ => K * Real.exp (-(c * t)) * ‖x 0 - y 0‖) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
    have h2 := (h.const_mul K).mul_const ‖x 0 - y 0‖
    simpa [Function.comp_def] using h2
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hexp
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact hF x y hx hy t ht

/-- **Synchronization of quorum-sensing networks.**
1. (Homogeneous nodes) In a quorum-sensing network (`IsQuorumNetworkSolution`) whose node
   dynamics $x \mapsto f(x, v(t), t)$ is contracting with rate $c > 0$ and gain $K$ for every
   input $v : \mathbb{R} \to D$ (`IsContractingSystemWith`), any two nodes satisfy
   $\|x_i(t) - x_j(t)\| \le K e^{-ct} \|x_i(0) - x_j(0)\|$ for every $t \ge 0$, so
   $\|x_i(t) - x_j(t)\| \to 0$, whatever the medium dynamics $g$ and the coupling $\Psi$.
2. (Heterogeneous nodes) In a quorum-sensing network with node types $\gamma$
   (`IsTypedQuorumNetworkSolution`) whose dynamics $x \mapsto f_p(x, v(t), t)$ of each type $p$
   is contracting for every input $v$ (`IsContractingSystem`), any two nodes $i$, $j$ of the
   same type satisfy $\|x_i(t) - x_j(t)\| \le K e^{-ct} \|x_i(0) - x_j(0)\|$ for every
   $t \ge 0$, for some $c > 0$ and $K$, so $\|x_i(t) - x_j(t)\| \to 0$, whatever $g$ and
   $\Psi$.
3. (Groups with local media) In a quorum-sensing network with local media
   (`IsGroupQuorumNetworkSolution`) whose dynamics $x \mapsto f_p(x, v(t), t)$ of each group $p$
   is contracting with rate $c_p > 0$ and gain $K_p$ for every input, any two nodes $i$, $j$ of
   the same group $p$ satisfy $\|x_i(t) - x_j(t)\| \le K_p e^{-c_p t} \|x_i(0) - x_j(0)\|$ for
   every $t \ge 0$, so $\|x_i(t) - x_j(t)\| \to 0$, whatever the medium dynamics $g_p$, the
   couplings $\Psi_p$ and $\varphi_p$ and the neighbourhoods $N_p$.

Source's version: for smooth fields on spaces $\mathbb{R}^n$, the source assumes for each input
$v$ a constant invertible matrix $\Theta$ and a $\lambda > 0$ with
$\mu(\Theta \, \partial f / \partial x \, \Theta^{-1}) \le -\lambda$ for all $x$ and $t \ge 0$,
for a matrix measure $\mu$ of one of the norms $|\cdot|_1$, $|\cdot|_2$, $|\cdot|_\infty$, with
no uniformity in $v$; the node types of its network (10) may have state spaces of different
dimensions.

Source: G. Russo and J.-J. E. Slotine, "Global convergence of quorum-sensing networks", Phys.
Rev. E 82 (2010), 041919; numbering of arXiv:1003.5704v2 (the version read), §3, Theorem 4
(item 1), Theorem 5 (item 2), and Theorem 4's argument applied in each group of the network (12)
(item 3). -/
theorem quorumSensing_synchronization :
    (∀ (f : E → D → ℝ → E) (c K : ℝ), 0 < c →
      (∀ v : ℝ → D, IsContractingSystemWith (fun x t => f x (v t) t) c K) →
      ∀ (g : D → P → ℝ → D) (Ψ : (ι → E) → P) (x : ι → ℝ → E) (z : ℝ → D),
        IsQuorumNetworkSolution f g Ψ x z → ∀ i j,
          (∀ t, 0 ≤ t → ‖x i t - x j t‖ ≤ K * Real.exp (-(c * t)) * ‖x i 0 - x j 0‖) ∧
            Tendsto (fun t => ‖x i t - x j t‖) atTop (𝓝 0)) ∧
    (∀ {T : Type u} (γ : ι → T) (f : T → E → D → ℝ → E),
      (∀ p (v : ℝ → D), IsContractingSystem (fun x t => f p x (v t) t)) →
      ∀ (g : D → P → ℝ → D) (Ψ : (ι → E) → P) (x : ι → ℝ → E) (z : ℝ → D),
        IsTypedQuorumNetworkSolution γ f g Ψ x z → ∀ i j, γ i = γ j →
          (∃ c > 0, ∃ K, ∀ t, 0 ≤ t →
            ‖x i t - x j t‖ ≤ K * Real.exp (-(c * t)) * ‖x i 0 - x j 0‖) ∧
            Tendsto (fun t => ‖x i t - x j t‖) atTop (𝓝 0)) ∧
    (∀ {G : Type u} (grp : ι → G) (f : G → E → D → ℝ → E) (c K : G → ℝ), (∀ p, 0 < c p) →
      (∀ p (v : ℝ → D), IsContractingSystemWith (fun x t => f p x (v t) t) (c p) (K p)) →
      ∀ (g : G → D → P → ℝ → D) (Ψ : ∀ p : G, ({i // grp i = p} → E) → P) (N : G → Finset G)
        (φ : G → D → D) (x : ι → ℝ → E) (z : G → ℝ → D),
        IsGroupQuorumNetworkSolution grp f g Ψ N φ x z → ∀ i j, grp i = grp j →
          (∀ t, 0 ≤ t →
            ‖x i t - x j t‖ ≤ K (grp i) * Real.exp (-(c (grp i) * t)) * ‖x i 0 - x j 0‖) ∧
            Tendsto (fun t => ‖x i t - x j t‖) atTop (𝓝 0)) := by
  refine ⟨fun f c K hc hf g Ψ x z hsol i j => ?_, fun γ f hf g Ψ x z hsol i j hij => ?_,
    fun grp f c K hc hf g Ψ N φ x z hsol i j hij => ?_⟩
  · exact converge_of_isContractingSystemWith (hf z) hc (fun t ht => hsol.1 i t ht)
      (fun t ht => hsol.1 j t ht)
  · obtain ⟨c, hc, K, hcK⟩ := hf (γ i) z
    have h := converge_of_isContractingSystemWith hcK hc (fun t ht => hsol.1 i t ht)
      (fun t ht => by
        have := hsol.1 j t ht
        rwa [← hij] at this)
    exact ⟨⟨c, hc, K, h.1⟩, h.2⟩
  · refine converge_of_isContractingSystemWith (hf (grp i) (z (grp i))) (hc (grp i))
      (fun t ht => hsol.1 i t ht) (fun t ht => ?_)
    have := hsol.1 j t ht
    rwa [← hij] at this

end Domains.Biology.Dynamics.QuorumSensingSynchronization
