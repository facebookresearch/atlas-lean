/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Network formation: pairwise stability versus efficiency

This module fixes the Jackson–Wolinsky network formation model on players $\{1, \dots, n\}$
(here $\mathrm{Fin}\ n$), with networks as simple graphs, and states the Jackson–Wolinsky
incompatibility theorem together with the characterization of efficient networks in the
connections model.
-/

@[expose] public section

namespace WantedExt.Economics.NetworkFormationStabilityWanted

/-- **Component subnetwork.** For a network $g$ and a connected component $C$ of $g$, the
subnetwork $h$ of $g$ consisting of the links of $g$ between players of $C$.

Source: Matthew O. Jackson and Asher Wolinsky, "A Strategic Model of Social and
Economic Networks", Journal of Economic Theory 71(1):44–74, 1996,
https://doi.org/10.1006/jeth.1996.0108. -/
def componentNet {n : ℕ} (g : SimpleGraph (Fin n)) (C : g.ConnectedComponent) :
    SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun a b => g.Adj a b ∧ g.connectedComponentMk a = C

/-- **Component additive value function.** A value function $v$ with $v(\varnothing) = 0$ is
component additive when $v(g) = \sum_{h \in C(g)} v(h)$ for every network $g$, the sum running
over the components of $g$ (isolated players contribute $v(\varnothing) = 0$).

Source: Matthew O. Jackson and Asher Wolinsky, "A Strategic Model of Social and
Economic Networks", Journal of Economic Theory 71(1):44–74, 1996,
https://doi.org/10.1006/jeth.1996.0108. -/
def IsComponentAdditive {n : ℕ} (v : SimpleGraph (Fin n) → ℝ) : Prop :=
  v ⊥ = 0 ∧ ∀ g : SimpleGraph (Fin n), v g = ∑ᶠ C : g.ConnectedComponent, v (componentNet g C)

/-- **Efficient network.** A network $g$ is efficient for $v$ when $v(g) \ge v(g')$ for every
network $g'$ (strongly efficient in Jackson and Wolinsky's terms).

Source: Matthew O. Jackson and Asher Wolinsky, "A Strategic Model of Social and
Economic Networks", Journal of Economic Theory 71(1):44–74, 1996,
https://doi.org/10.1006/jeth.1996.0108. -/
def IsEfficient {n : ℕ} (v : SimpleGraph (Fin n) → ℝ) (g : SimpleGraph (Fin n)) : Prop :=
  ∀ g' : SimpleGraph (Fin n), v g' ≤ v g

/-- **Allocation rule.** $Y(g, v) \in \mathbb{R}^N$ with $\sum_{i \in N} Y_i(g, v) = v(g)$ for
every network $g$ and value function $v$ with $v(\varnothing) = 0$.

Source: Matthew O. Jackson and Asher Wolinsky, "A Strategic Model of Social and
Economic Networks", Journal of Economic Theory 71(1):44–74, 1996,
https://doi.org/10.1006/jeth.1996.0108. -/
def IsAllocationRule {n : ℕ}
    (Y : SimpleGraph (Fin n) → (SimpleGraph (Fin n) → ℝ) → Fin n → ℝ) : Prop :=
  ∀ (g : SimpleGraph (Fin n)) (v : SimpleGraph (Fin n) → ℝ), v ⊥ = 0 → ∑ i, Y g v i = v g

/-- **Component balanced allocation rule.** $\sum_{i \in N(h)} Y_i(g, v) = v(h)$ for every
component additive $v$, every network $g$ and every component $h$ of $g$ containing at
least one link (isolated players are covered by budget balance alone).

Source: Matthew O. Jackson and Asher Wolinsky, "A Strategic Model of Social and
Economic Networks", Journal of Economic Theory 71(1):44–74, 1996,
https://doi.org/10.1006/jeth.1996.0108. -/
def IsComponentBalanced {n : ℕ}
    (Y : SimpleGraph (Fin n) → (SimpleGraph (Fin n) → ℝ) → Fin n → ℝ) : Prop :=
  ∀ v : SimpleGraph (Fin n) → ℝ, IsComponentAdditive v →
    ∀ (g : SimpleGraph (Fin n)) (C : g.ConnectedComponent), componentNet g C ≠ ⊥ →
      ∑ᶠ i ∈ {i : Fin n | g.connectedComponentMk i = C}, Y g v i = v (componentNet g C)

/-- **Anonymous allocation rule.** For every permutation $\varphi$ of the players,
$Y_{\varphi(i)}(g^\varphi, v^\varphi) = Y_i(g, v)$, where $g^\varphi$ relabels the players of
$g$ by $\varphi$ and $v^\varphi(g^\varphi) = v(g)$.

Source: Matthew O. Jackson and Asher Wolinsky, "A Strategic Model of Social and
Economic Networks", Journal of Economic Theory 71(1):44–74, 1996,
https://doi.org/10.1006/jeth.1996.0108. -/
def IsAnonymous {n : ℕ}
    (Y : SimpleGraph (Fin n) → (SimpleGraph (Fin n) → ℝ) → Fin n → ℝ) : Prop :=
  ∀ (φ : Equiv.Perm (Fin n)) (g : SimpleGraph (Fin n)) (v : SimpleGraph (Fin n) → ℝ)
    (i : Fin n),
    Y (g.map φ.toEmbedding) (fun g' => v (g'.map φ.symm.toEmbedding)) (φ i) = Y g v i

/-- **Adding a link.** $g + ij = g \cup \{ij\}$.

Source: Matthew O. Jackson and Asher Wolinsky, "A Strategic Model of Social and
Economic Networks", Journal of Economic Theory 71(1):44–74, 1996,
https://doi.org/10.1006/jeth.1996.0108. -/
def addLink {n : ℕ} (g : SimpleGraph (Fin n)) (i j : Fin n) : SimpleGraph (Fin n) :=
  g ⊔ SimpleGraph.fromEdgeSet {s(i, j)}

/-- **Removing a link.** $g - ij = g \setminus \{ij\}$.

Source: Matthew O. Jackson and Asher Wolinsky, "A Strategic Model of Social and
Economic Networks", Journal of Economic Theory 71(1):44–74, 1996,
https://doi.org/10.1006/jeth.1996.0108. -/
def removeLink {n : ℕ} (g : SimpleGraph (Fin n)) (i j : Fin n) : SimpleGraph (Fin n) :=
  g \ SimpleGraph.fromEdgeSet {s(i, j)}

/-- **Pairwise stability.** A network $g$ is pairwise stable for $v$ and $Y$ when no player
wants to cut a link, $Y_i(g, v) \ge Y_i(g - ij, v)$ and $Y_j(g, v) \ge Y_j(g - ij, v)$ for every
$ij \in g$, and for every $ij \notin g$ with $i \ne j$, if
$Y_i(g + ij, v) > Y_i(g, v)$ then $Y_j(g + ij, v) < Y_j(g, v)$.

Source: Matthew O. Jackson and Asher Wolinsky, "A Strategic Model of Social and
Economic Networks", Journal of Economic Theory 71(1):44–74, 1996,
https://doi.org/10.1006/jeth.1996.0108. -/
def IsPairwiseStable {n : ℕ}
    (Y : SimpleGraph (Fin n) → (SimpleGraph (Fin n) → ℝ) → Fin n → ℝ)
    (v : SimpleGraph (Fin n) → ℝ) (g : SimpleGraph (Fin n)) : Prop :=
  (∀ i j : Fin n, g.Adj i j →
    Y (removeLink g i j) v i ≤ Y g v i ∧ Y (removeLink g i j) v j ≤ Y g v j) ∧
    ∀ i j : Fin n, i ≠ j → ¬ g.Adj i j → Y g v i < Y (addLink g i j) v i →
      Y (addLink g i j) v j < Y g v j

/-- **Connections-model payoff.** Player $i$'s payoff is
$u_i(g) = \sum_{j \ne i} \delta^{t(ij)} - c \cdot |\{j : ij \in g\}|$, where $t(ij)$ is the
length of a shortest path between $i$ and $j$ and $\delta^{t(ij)} = 0$ when no path exists.

Source: Matthew O. Jackson and Asher Wolinsky, "A Strategic Model of Social and
Economic Networks", Journal of Economic Theory 71(1):44–74, 1996,
https://doi.org/10.1006/jeth.1996.0108. -/
noncomputable def connectionsPayoff {n : ℕ} (δ c : ℝ) (g : SimpleGraph (Fin n)) (i : Fin n) :
    ℝ :=
  open Classical in
  (∑ j ∈ Finset.univ.erase i, if g.Reachable i j then δ ^ g.dist i j else 0) -
    c * (Finset.univ.filter fun j => g.Adj i j).card

/-- **Connections-model value.** $v(g) = \sum_i u_i(g)$.

Source: Matthew O. Jackson and Asher Wolinsky, "A Strategic Model of Social and
Economic Networks", Journal of Economic Theory 71(1):44–74, 1996,
https://doi.org/10.1006/jeth.1996.0108. -/
noncomputable def connectionsValue {n : ℕ} (δ c : ℝ) (g : SimpleGraph (Fin n)) : ℝ :=
  ∑ i, connectionsPayoff δ c g i

/-- **Star with center $k$.** The network with the $n - 1$ links $kj$, $j \ne k$.

Source: Matthew O. Jackson and Asher Wolinsky, "A Strategic Model of Social and
Economic Networks", Journal of Economic Theory 71(1):44–74, 1996,
https://doi.org/10.1006/jeth.1996.0108. -/
def star {n : ℕ} (k : Fin n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun a b => a = k ∨ b = k

/-- **Jackson–Wolinsky theorem: pairwise stability versus efficiency.** With $n \ge 3$ players
there is no allocation rule $Y$ that is anonymous and component balanced and such that, for
every component additive value function $v$, at least one efficient network is pairwise stable
for $v$ and $Y$. In the connections model with $0 < \delta < 1$ and link cost $c > 0$, the
efficient networks are: the complete network alone if $c < \delta - \delta^2$; the stars, the
networks with $n - 1$ links all sharing one center player, unique up to relabeling the center
(every star is efficient and every efficient network is a star with some center), if
$\delta - \delta^2 < c < \delta + \frac{(n-2)\delta^2}{2}$; and the empty network alone if
$c > \delta + \frac{(n-2)\delta^2}{2}$.

Source: Matthew O. Jackson and Asher Wolinsky, "A Strategic Model of Social and
Economic Networks", Journal of Economic Theory 71(1):44–74, 1996,
https://doi.org/10.1006/jeth.1996.0108. -/
public theorem_wanted jacksonWolinsky (n : ℕ) (hn : 3 ≤ n) :
    (¬ ∃ Y : SimpleGraph (Fin n) → (SimpleGraph (Fin n) → ℝ) → Fin n → ℝ,
        IsAllocationRule Y ∧ IsAnonymous Y ∧ IsComponentBalanced Y ∧
          ∀ v : SimpleGraph (Fin n) → ℝ, IsComponentAdditive v →
            ∃ g : SimpleGraph (Fin n), IsEfficient v g ∧ IsPairwiseStable Y v g) ∧
      ∀ δ c : ℝ, 0 < δ → δ < 1 → 0 < c →
        (c < δ - δ ^ 2 →
          ∀ g : SimpleGraph (Fin n), IsEfficient (connectionsValue δ c) g ↔ g = ⊤) ∧
        (δ - δ ^ 2 < c → c < δ + ((n : ℝ) - 2) * δ ^ 2 / 2 →
          ∀ g : SimpleGraph (Fin n), IsEfficient (connectionsValue δ c) g ↔ ∃ k, g = star k) ∧
        (δ + ((n : ℝ) - 2) * δ ^ 2 / 2 < c →
          ∀ g : SimpleGraph (Fin n), IsEfficient (connectionsValue δ c) g ↔ g = ⊥)

end WantedExt.Economics.NetworkFormationStabilityWanted
