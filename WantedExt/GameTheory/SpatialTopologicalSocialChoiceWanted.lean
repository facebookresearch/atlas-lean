/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card

/-!
# Spatial and topological social choice

Statements of McKelvey's chaos theorem, Plott's symmetry condition for the majority core and
Chichilnisky's topological impossibility theorem. The policy space is
`EuclideanSpace ℝ (Fin m)` and voters `Fin n` have Euclidean preferences with ideal points
`x : Fin n → EuclideanSpace ℝ (Fin m)`.
-/

@[expose] public section

namespace WantedExt.GameTheory.SpatialTopologicalSocialChoiceWanted

/-- **Strict majority relation.** `y` beats `z` by strict majority, `y P z`, if more than
`n / 2` voters are strictly closer to `y` than to `z`: `n < 2 * #{i | ‖y - xᵢ‖ < ‖z - xᵢ‖}`.

Source: Richard D. McKelvey, *Intransitivities in multidimensional voting models and some
implications for agenda control*, Journal of Economic Theory 12(3):472–482, 1976,
https://doi.org/10.1016/0022-0531(76)90040-5. -/
public def MajorityPrefers {m n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin m))
    (y z : EuclideanSpace ℝ (Fin m)) : Prop :=
  n < 2 * (Finset.univ.filter (fun i => dist y (x i) < dist z (x i))).card

/-- **Majority core point.** `p` is a majority core point if its win set is empty: no `y`
satisfies `y P p`.

Source: Norman Schofield, *Instability of Simple Dynamic Games*, The Review of Economic Studies
45(3):575–594, 1978, https://doi.org/10.2307/2297259. -/
public def IsMajorityCorePoint {m n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ y, ¬ MajorityPrefers x y p

/-- **Majority agenda path.** `b` is reachable from `a` if there is a finite sequence
`a = z₀, z₁, …, zₖ = b` with `zⱼ P zⱼ₋₁` for every `j`.

Source: Richard D. McKelvey, *Intransitivities in multidimensional voting models and some
implications for agenda control*, Journal of Economic Theory 12(3):472–482, 1976,
https://doi.org/10.1016/0022-0531(76)90040-5. -/
public def IsReachableByMajorityAgenda {m n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin m))
    (a b : EuclideanSpace ℝ (Fin m)) : Prop :=
  Relation.ReflTransGen (fun z z' => MajorityPrefers x z' z) a b

/-- **McKelvey's multidimensional chaos theorem.** Let `m ≥ 2` and let `n ≥ 3` be odd. If the
majority core of the Euclidean voting model with ideal points `x` is empty, then for all
`a, b ∈ ℝᵐ` there is a majority agenda path from `a` to `b`.

Source: Richard D. McKelvey, *Intransitivities in multidimensional voting models and some
implications for agenda control*, Journal of Economic Theory 12(3):472–482, 1976,
https://doi.org/10.1016/0022-0531(76)90040-5. -/
public theorem_wanted mckelvey_multidimensional_chaos {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n)
    (hodd : Odd n) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (hcore : ∀ p, ¬ IsMajorityCorePoint x p) (a b : EuclideanSpace ℝ (Fin m)) :
    IsReachableByMajorityAgenda x a b

open scoped Classical in
/-- **Voters on a ray.** The number of voters `i ≠ i₀` whose ideal point satisfies
`xᵢ - p = t • u` for some `t > 0`.

Source: Judith Sloss, *Stable outcomes in majority rule voting games*, Public Choice 15:19–48,
1973, https://doi.org/10.1007/bf01718841. -/
public noncomputable def rayCount {m n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin m))
    (p u : EuclideanSpace ℝ (Fin m)) (i₀ : Fin n) : ℕ :=
  (Finset.univ.filter (fun i => i ≠ i₀ ∧ ∃ t : ℝ, 0 < t ∧ x i - p = t • u)).card

/-- **Plott's symmetry condition for the majority core.** Let `m ≥ 2`, let `n ≥ 3` be odd, and
let the ideal points `x₁, …, xₙ` be pairwise distinct. A point `p` is a majority core point if
and only if `p = x_{i₀}` for a voter `i₀` and, for every unit vector `u`, the number of voters
`i ≠ i₀` with `xᵢ - p` a positive multiple of `u` equals the number with `xᵢ - p` a positive
multiple of `-u`. Equivalently, `p` is a majority core point if and only if `p = x_{i₀}` for a
voter `i₀` and the other voters can be paired off by a fixed-point-free involution `σ` such
that `p` lies in the open segment between `xᵢ` and `x_{σ i}` for every `i ≠ i₀`.

Sources: Charles R. Plott, *A Notion of Equilibrium and Its Possibility Under Majority Rule*,
The American Economic Review 57(4):787–806, 1967; Judith Sloss, *Stable outcomes in majority
rule voting games*, Public Choice 15:19–48, 1973, https://doi.org/10.1007/bf01718841; Norman
Schofield, *Instability of Simple Dynamic Games*, The Review of Economic Studies
45(3):575–594, 1978, https://doi.org/10.2307/2297259. -/
public theorem_wanted plott_symmetry_majority_core {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n)
    (hodd : Odd n) (x : Fin n → EuclideanSpace ℝ (Fin m)) (hx : Function.Injective x)
    (p : EuclideanSpace ℝ (Fin m)) :
    (IsMajorityCorePoint x p ↔ ∃ i₀, x i₀ = p ∧ ∀ u : EuclideanSpace ℝ (Fin m), ‖u‖ = 1 →
      rayCount x p u i₀ = rayCount x p (-u) i₀) ∧
    (IsMajorityCorePoint x p ↔ ∃ i₀, x i₀ = p ∧ ∃ σ : Equiv.Perm (Fin n), σ i₀ = i₀ ∧
      ∀ i, i ≠ i₀ → σ i ≠ i ∧ σ (σ i) = i ∧
        ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p = t • x i + (1 - t) • x (σ i))

/-- **Anonymous aggregation rule.** A rule `F : (S^{m-1})ⁿ → S^{m-1}` on linear preferences is
anonymous if `F (p ∘ σ) = F p` for every permutation `σ` of the voters.

Source: Graciela Chichilnisky, *Social Aggregation Rules and Continuity*, The Quarterly Journal
of Economics 97(2):337–352, 1982, https://doi.org/10.2307/1880762. -/
public def IsAnonymousRule {m n : ℕ}
    (F : (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (p : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1),
    F (fun i => p (σ i)) = F p

/-- **Respect of unanimity.** `F (p, …, p) = p` for every unit vector `p`.

Source: Graciela Chichilnisky, *Social Aggregation Rules and Continuity*, The Quarterly Journal
of Economics 97(2):337–352, 1982, https://doi.org/10.2307/1880762. -/
public def RespectsUnanimity {m n : ℕ}
    (F : (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) : Prop :=
  ∀ q, F (fun _ => q) = q

/-- **Chichilnisky's topological impossibility theorem.** Let `m ≥ 2` and `n ≥ 2`, and identify
linear preferences on `ℝᵐ` with unit vectors `p ∈ S^{m-1}`. There is no aggregation rule
`F : (S^{m-1})ⁿ → S^{m-1}` that is continuous, anonymous and respectful of unanimity.

Sources: Graciela Chichilnisky, *Social choice and the topology of spaces of preferences*,
Advances in Mathematics 37(2):165–176, 1980, https://doi.org/10.1016/0001-8708(80)90032-8;
Graciela Chichilnisky, *Social Aggregation Rules and Continuity*, The Quarterly Journal of
Economics 97(2):337–352, 1982, https://doi.org/10.2307/1880762. -/
public theorem_wanted chichilnisky_topological_impossibility {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) :
    ¬ ∃ F : (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      Continuous F ∧ IsAnonymousRule F ∧ RespectsUnanimity F

end WantedExt.GameTheory.SpatialTopologicalSocialChoiceWanted

end
