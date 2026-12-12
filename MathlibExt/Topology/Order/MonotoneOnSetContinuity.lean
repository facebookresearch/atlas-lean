/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Order.CompleteLattice.Basic

/-!
# Limits and continuity of monotone functions on arbitrary sets

Following Lebl, *Basic Analysis I* (v6.3), §3.6, this file treats a function that is monotone
on an arbitrary subset `S` of a linear order.

* The one-sided limits at a point `c`, and the limits at `+∞` and `-∞`, of a function monotone on
  `S` are the supremum or infimum of its values on the relevant part of `S` (Lebl,
  Proposition 3.6.2). The values lie in a complete linear order, such as the extended reals, so
  that an unbounded set of values gives an infinite limit.

The next three statements describe the real-to-real case. The theorem docstrings give their
hypotheses for general linear orders.

* A function monotone on a set `S` whose image is order-connected is continuous on `S`.
* A monotone function on an order-connected set is continuous on it if and only if its image is
  order-connected (Lebl, Corollary 3.6.3).
* The inverse of a strictly monotone function on an order-connected set is continuous on the
  image (Lebl, Proposition 3.6.6).

## Main results

* `MonotoneOn.tendsto_nhdsWithin_inter_Iio_biSup` and its three companions for `Ioi`, `atTop`
  and `atBot`, with the `AntitoneOn` versions.
* `MonotoneOn.continuousOn_of_ordConnected_image`
* `continuousOn_iff_ordConnected_image_of_monotoneOn_or_antitoneOn`
* `continuousOn_invFunOn_image_of_strictMonoOn_or_strictAntiOn`
-/

@[expose] public section

open Set Filter Topology Function

section Limits

variable {α β : Type*} [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
  {f : α → β} {S : Set α}

/-- **Left limit of a monotone function on a set.** Let $\alpha$ be a linear order with its order
topology, $\beta$ a complete linear order with its order topology (for example the extended reals
$[-\infty, \infty]$), $S \subseteq \alpha$, $c \in \alpha$ and $f \colon \alpha \to \beta$
increasing on $S$ (that is, $f(x) \le f(y)$ whenever $x, y \in S$ and $x \le y$). Then $f(x)$ tends
to $\sup\{f(x) : x \in S,\ x < c\}$ as $x$ tends to $c$ within $S \cap (-\infty, c)$.

No hypothesis on $c$ is needed. When $c$ is a cluster point of $S \cap (-\infty, c)$, as the source
assumes, this is the left-hand limit $\lim_{x \to c^-} f(x)$ of the restriction of $f$ to $S$.

Source: Lebl, Basic Analysis I, v6.3, Proposition 3.6.2, §3.6,
p. 149 (the left-hand limit of an increasing
function, for real-valued functions on a subset of $\mathbb{R}$, where a supremum $\infty$ means
divergence to $\infty$); derived here in this generality. -/
theorem MonotoneOn.tendsto_nhdsWithin_inter_Iio_biSup [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] (hf : MonotoneOn f S) (c : α) :
    Tendsto f (𝓝[S ∩ Iio c] c) (𝓝 (⨆ x ∈ S ∩ Iio c, f x)) := by
  refine tendsto_order.2 ⟨fun l hl => ?_, fun m hm => ?_⟩
  · obtain ⟨z, hz, hlz⟩ := lt_biSup_iff.1 hl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hz.2)]
      with x hx hzx
    exact hlz.trans_le (hf hz.1 hx.1 (le_of_lt hzx))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (le_biSup f hx).trans_lt hm

/-- **Right limit of a monotone function on a set.** Let $\alpha$ be a linear order with its order
topology, $\beta$ a complete linear order with its order topology (for example the extended reals
$[-\infty, \infty]$), $S \subseteq \alpha$, $c \in \alpha$ and $f \colon \alpha \to \beta$
increasing on $S$. Then $f(x)$ tends to $\inf\{f(x) : x \in S,\ x > c\}$ as $x$ tends to $c$ within
$S \cap (c, \infty)$.

No hypothesis on $c$ is needed. When $c$ is a cluster point of $S \cap (c, \infty)$, as the source
assumes, this is the right-hand limit $\lim_{x \to c^+} f(x)$ of the restriction of $f$ to $S$.

Source: Lebl, Basic Analysis I, v6.3, Proposition 3.6.2, §3.6,
p. 149 (the right-hand limit of an increasing
function, for real-valued functions on a subset of $\mathbb{R}$, where an infimum $-\infty$ means
divergence to $-\infty$); derived here in this generality. -/
theorem MonotoneOn.tendsto_nhdsWithin_inter_Ioi_biInf [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] (hf : MonotoneOn f S) (c : α) :
    Tendsto f (𝓝[S ∩ Ioi c] c) (𝓝 (⨅ x ∈ S ∩ Ioi c, f x)) := by
  refine tendsto_order.2 ⟨fun l hl => ?_, fun m hm => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact hl.trans_le (biInf_le f hx)
  · obtain ⟨z, hz, hzm⟩ := lt_biSup_iff (α := βᵒᵈ).1 hm
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hz.2)]
      with x hx hxz
    exact (hf hx.1 hz.1 (le_of_lt hxz)).trans_lt hzm

/-- **Limit at $+\infty$ of a monotone function on a set.** Let $\alpha$ be a preorder, $\beta$ a
complete linear order with its order topology (for example the extended reals $[-\infty, \infty]$),
$S \subseteq \alpha$ and $f \colon \alpha \to \beta$ increasing on $S$. Then $f(x)$ tends to
$\sup\{f(x) : x \in S\}$ as $x \in S$ tends to $+\infty$, that is, along the filter generated by the
sets $\{x \in S : x \ge M\}$ for $M \in \alpha$.

No hypothesis on $S$ is needed for the filter statement. When $\alpha=\mathbb R$ and $S$ is
unbounded above, this is the usual limit along $S$ at $+\infty$.

Source: Lebl, Basic Analysis I, v6.3, Proposition 3.6.2, §3.6, p. 149 (the limit at $\infty$ of an
increasing function, for real-valued functions on a subset of $\mathbb{R}$, where a supremum
$\infty$ means divergence to $\infty$); derived here in this generality. -/
theorem MonotoneOn.tendsto_atTop_inf_principal_biSup [Preorder α] (hf : MonotoneOn f S) :
    Tendsto f (atTop ⊓ 𝓟 S) (𝓝 (⨆ x ∈ S, f x)) := by
  refine tendsto_order.2 ⟨fun l hl => ?_, fun m hm => ?_⟩
  · obtain ⟨z, hz, hlz⟩ := lt_biSup_iff.1 hl
    filter_upwards [mem_inf_of_left (Ici_mem_atTop z), mem_inf_of_right (mem_principal_self S)]
      with x hzx hx
    exact hlz.trans_le (hf hz hx hzx)
  · filter_upwards [mem_inf_of_right (mem_principal_self S)] with x hx
    exact (le_biSup f hx).trans_lt hm

/-- **Limit at $-\infty$ of a monotone function on a set.** Let $\alpha$ be a preorder, $\beta$ a
complete linear order with its order topology (for example the extended reals $[-\infty, \infty]$),
$S \subseteq \alpha$ and $f \colon \alpha \to \beta$ increasing on $S$. Then $f(x)$ tends to
$\inf\{f(x) : x \in S\}$ as $x \in S$ tends to $-\infty$, that is, along the filter generated by the
sets $\{x \in S : x \le M\}$ for $M \in \alpha$.

No hypothesis on $S$ is needed for the filter statement. When $\alpha=\mathbb R$ and $S$ is
unbounded below, this is the usual limit along $S$ at $-\infty$.

Source: Lebl, Basic Analysis I, v6.3, Proposition 3.6.2, §3.6, p. 149 (the limit at $-\infty$ of an
increasing function, for real-valued functions on a subset of $\mathbb{R}$, where an infimum
$-\infty$ means divergence to $-\infty$); derived here in this generality. -/
theorem MonotoneOn.tendsto_atBot_inf_principal_biInf [Preorder α] (hf : MonotoneOn f S) :
    Tendsto f (atBot ⊓ 𝓟 S) (𝓝 (⨅ x ∈ S, f x)) := by
  refine tendsto_order.2 ⟨fun l hl => ?_, fun m hm => ?_⟩
  · filter_upwards [mem_inf_of_right (mem_principal_self S)] with x hx
    exact hl.trans_le (biInf_le f hx)
  · obtain ⟨z, hz, hzm⟩ := lt_biSup_iff (α := βᵒᵈ).1 hm
    filter_upwards [mem_inf_of_left (Iic_mem_atBot z), mem_inf_of_right (mem_principal_self S)]
      with x hxz hx
    exact (hf hx hz hxz).trans_lt hzm

/-- **Left limit of an antitone function on a set.** Let $\alpha$ be a linear order with its order
topology, $\beta$ a complete linear order with its order topology (for example the extended reals
$[-\infty, \infty]$), $S \subseteq \alpha$, $c \in \alpha$ and $g \colon \alpha \to \beta$
decreasing on $S$ (that is, $g(x) \ge g(y)$ whenever $x, y \in S$ and $x \le y$). Then $g(x)$ tends
to $\inf\{g(x) : x \in S,\ x < c\}$ as $x$ tends to $c$ within $S \cap (-\infty, c)$.

No hypothesis on $c$ is needed. When $c$ is a cluster point of $S \cap (-\infty, c)$, as the source
assumes, this is the left-hand limit $\lim_{x \to c^-} g(x)$ of the restriction of $g$ to $S$.

Source: Lebl, Basic Analysis I, v6.3, Proposition 3.6.2, §3.6,
p. 149 (the left-hand limit of a decreasing
function, for real-valued functions on a subset of $\mathbb{R}$, where an infimum $-\infty$ means
divergence to $-\infty$); derived here in this generality. -/
theorem AntitoneOn.tendsto_nhdsWithin_inter_Iio_biInf [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] {g : α → β} (hg : AntitoneOn g S) (c : α) :
    Tendsto g (𝓝[S ∩ Iio c] c) (𝓝 (⨅ x ∈ S ∩ Iio c, g x)) :=
  MonotoneOn.tendsto_nhdsWithin_inter_Iio_biSup (β := βᵒᵈ) hg.dual_right c

/-- **Right limit of an antitone function on a set.** Let $\alpha$ be a linear order with its order
topology, $\beta$ a complete linear order with its order topology (for example the extended reals
$[-\infty, \infty]$), $S \subseteq \alpha$, $c \in \alpha$ and $g \colon \alpha \to \beta$
decreasing on $S$. Then $g(x)$ tends to $\sup\{g(x) : x \in S,\ x > c\}$ as $x$ tends to $c$ within
$S \cap (c, \infty)$.

No hypothesis on $c$ is needed. When $c$ is a cluster point of $S \cap (c, \infty)$, as the source
assumes, this is the right-hand limit $\lim_{x \to c^+} g(x)$ of the restriction of $g$ to $S$.

Source: Lebl, Basic Analysis I, v6.3, Proposition 3.6.2, §3.6,
p. 149 (the right-hand limit of a decreasing
function, for real-valued functions on a subset of $\mathbb{R}$, where a supremum $\infty$ means
divergence to $\infty$); derived here in this generality. -/
theorem AntitoneOn.tendsto_nhdsWithin_inter_Ioi_biSup [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] {g : α → β} (hg : AntitoneOn g S) (c : α) :
    Tendsto g (𝓝[S ∩ Ioi c] c) (𝓝 (⨆ x ∈ S ∩ Ioi c, g x)) :=
  MonotoneOn.tendsto_nhdsWithin_inter_Ioi_biInf (β := βᵒᵈ) hg.dual_right c

/-- **Limit at $+\infty$ of an antitone function on a set.** Let $\alpha$ be a preorder, $\beta$ a
complete linear order with its order topology (for example the extended reals $[-\infty, \infty]$),
$S \subseteq \alpha$ and $g \colon \alpha \to \beta$ decreasing on $S$. Then $g(x)$ tends to
$\inf\{g(x) : x \in S\}$ as $x \in S$ tends to $+\infty$, that is, along the filter generated by the
sets $\{x \in S : x \ge M\}$ for $M \in \alpha$.

No hypothesis on $S$ is needed for the filter statement. When $\alpha=\mathbb R$ and $S$ is
unbounded above, this is the usual limit along $S$ at $+\infty$.

Source: Lebl, Basic Analysis I, v6.3, Proposition 3.6.2, §3.6,
p. 149 (the limit at $\infty$ of a decreasing
function, for real-valued functions on a subset of $\mathbb{R}$, where an infimum $-\infty$ means
divergence to $-\infty$); derived here in this generality. -/
theorem AntitoneOn.tendsto_atTop_inf_principal_biInf [Preorder α] {g : α → β}
    (hg : AntitoneOn g S) :
    Tendsto g (atTop ⊓ 𝓟 S) (𝓝 (⨅ x ∈ S, g x)) :=
  MonotoneOn.tendsto_atTop_inf_principal_biSup (β := βᵒᵈ) hg.dual_right

/-- **Limit at $-\infty$ of an antitone function on a set.** Let $\alpha$ be a preorder, $\beta$ a
complete linear order with its order topology (for example the extended reals $[-\infty, \infty]$),
$S \subseteq \alpha$ and $g \colon \alpha \to \beta$ decreasing on $S$. Then $g(x)$ tends to
$\sup\{g(x) : x \in S\}$ as $x \in S$ tends to $-\infty$, that is, along the filter generated by the
sets $\{x \in S : x \le M\}$ for $M \in \alpha$.

No hypothesis on $S$ is needed for the filter statement. When $\alpha=\mathbb R$ and $S$ is
unbounded below, this is the usual limit along $S$ at $-\infty$.

Source: Lebl, Basic Analysis I, v6.3, Proposition 3.6.2, §3.6, p. 149 (the limit at $-\infty$ of a
decreasing function, for real-valued functions on a subset of $\mathbb{R}$, where a supremum
$\infty$ means divergence to $\infty$); derived here in this generality. -/
theorem AntitoneOn.tendsto_atBot_inf_principal_biSup [Preorder α] {g : α → β}
    (hg : AntitoneOn g S) :
    Tendsto g (atBot ⊓ 𝓟 S) (𝓝 (⨆ x ∈ S, g x)) :=
  MonotoneOn.tendsto_atBot_inf_principal_biInf (β := βᵒᵈ) hg.dual_right

end Limits

section Continuity

variable {α β : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [LinearOrder β] [TopologicalSpace β] [OrderTopology β]

/-- **A monotone function with order-connected image is continuous.** Let $\alpha$ and $\beta$ be
linear orders with their order topologies, $\beta$ densely ordered, $S \subseteq \alpha$ and
$f \colon \alpha \to \beta$ increasing on $S$. If the image $f(S)$ is order-connected (whenever
$u \le w \le v$ with $u, v \in f(S)$, also $w \in f(S)$), then $f$ is continuous on $S$: for each
$c \in S$, $f(x) \to f(c)$ as $x \to c$ within $S$.

Source: derived here. -/
theorem MonotoneOn.continuousOn_of_ordConnected_image [DenselyOrdered β] {f : α → β}
    {S : Set α} (hf : MonotoneOn f S) (himg : (f '' S).OrdConnected) : ContinuousOn f S := by
  intro c hc
  refine tendsto_order.2 ⟨fun l hl => ?_, fun m hm => ?_⟩
  · by_cases hex : ∃ y ∈ S, f y < f c
    · obtain ⟨y, hy, hyc⟩ := hex
      obtain ⟨v, hv1, hv2⟩ := exists_between (max_lt hl hyc)
      obtain ⟨z, hz, rfl⟩ := himg.out (mem_image_of_mem f hy) (mem_image_of_mem f hc)
        ⟨(le_max_right l (f y)).trans hv1.le, hv2.le⟩
      have hzc : z < c := lt_of_not_ge fun h => (hf hc hz h).not_gt hv2
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hzc)]
        with x hx hzx
      exact ((le_max_left l (f y)).trans_lt hv1).trans_le (hf hz hx (le_of_lt hzx))
    · simp only [not_exists, not_and, not_lt] at hex
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hl.trans_le (hex x hx)
  · by_cases hex : ∃ y ∈ S, f c < f y
    · obtain ⟨y, hy, hcy⟩ := hex
      obtain ⟨v, hv1, hv2⟩ := exists_between (lt_min hm hcy)
      obtain ⟨z, hz, rfl⟩ := himg.out (mem_image_of_mem f hc) (mem_image_of_mem f hy)
        ⟨hv1.le, hv2.le.trans (min_le_right m (f y))⟩
      have hcz : c < z := lt_of_not_ge fun h => (hf hz hc h).not_gt hv1
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hcz)]
        with x hx hxz
      exact (hf hx hz (le_of_lt hxz)).trans_lt (hv2.trans_le (min_le_left m (f y)))
    · simp only [not_exists, not_and, not_lt] at hex
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hex x hx).trans_lt hm

/-- An antitone function between linear orders with their order topologies, with densely ordered
codomain and order-connected image on a set, is continuous on that set. -/
private theorem AntitoneOn.continuousOn_of_ordConnected_image [DenselyOrdered β] {f : α → β}
    {S : Set α} (hf : AntitoneOn f S) (himg : (f '' S).OrdConnected) : ContinuousOn f S := by
  have himg' : ((OrderDual.toDual ∘ f) '' S).OrdConnected :=
    ⟨fun _ hx _ hy _ hz => himg.out hy hx ⟨hz.2, hz.1⟩⟩
  exact MonotoneOn.continuousOn_of_ordConnected_image (β := βᵒᵈ) hf.dual_right himg'

/-- **Continuity of the inverse of a strictly monotone function.** Let $\alpha$ be a densely ordered
linear order and $\beta$ a linear order, both with their order topologies (for example
$\alpha = \beta = \mathbb{R}$), $\alpha$ nonempty, $I \subseteq \alpha$ order-connected (whenever
$a \le x \le b$ with $a, b \in I$, also $x \in I$) and $f \colon \alpha \to \beta$ strictly
increasing on $I$ or strictly decreasing on $I$. Let $f^{-1} \colon \beta \to \alpha$ send each
$y \in f(I)$ to the unique $x \in I$ with $f(x) = y$ (its values off $f(I)$ are irrelevant). Then
$f^{-1}$ is continuous on $f(I)$. No continuity of $f$ is assumed, and $f(I)$ need not be
order-connected.

Source: Lebl, Basic Analysis I, v6.3, Proposition 3.6.6, §3.6,
p. 152, states this for real-valued $f$ on an
interval $I \subseteq \mathbb{R}$; derived here in this generality. -/
theorem continuousOn_invFunOn_image_of_strictMonoOn_or_strictAntiOn [DenselyOrdered α]
    [Nonempty α] {f : α → β} {I : Set α} (hI : I.OrdConnected)
    (hf : StrictMonoOn f I ∨ StrictAntiOn f I) :
    ContinuousOn (invFunOn f I) (f '' I) := by
  have hinj : InjOn f I := by
    rcases hf with hf | hf
    · exact hf.injOn
    · exact hf.injOn
  have hmem : ∀ y ∈ f '' I, invFunOn f I y ∈ I := fun y hy => invFunOn_mem hy
  have hinv : ∀ y ∈ f '' I, f (invFunOn f I y) = y := fun y hy => invFunOn_eq hy
  have himg : invFunOn f I '' (f '' I) = I := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact hmem y hy
    · refine ⟨f x, mem_image_of_mem f hx, hinj (hmem _ (mem_image_of_mem f hx)) hx ?_⟩
      exact hinv _ (mem_image_of_mem f hx)
  rw [← himg] at hI
  rcases hf with hf | hf
  · refine MonotoneOn.continuousOn_of_ordConnected_image (fun y hy y' hy' hyy' => ?_) hI
    rw [← hf.le_iff_le (hmem y hy) (hmem y' hy'), hinv y hy, hinv y' hy']
    exact hyy'
  · refine AntitoneOn.continuousOn_of_ordConnected_image (fun y hy y' hy' hyy' => ?_) hI
    rw [← hf.le_iff_ge (hmem y hy) (hmem y' hy'), hinv y hy, hinv y' hy']
    exact hyy'

end Continuity

/-- **Continuity of a monotone function on an interval.** Let $\alpha$ be a densely ordered
conditionally complete linear order with its order topology (for example $\mathbb{R}$), $\beta$ a
densely ordered linear order with its order topology (for example $\mathbb{R}$),
$I \subseteq \alpha$ order-connected (whenever $a \le x \le b$ with $a, b \in I$, also $x \in I$)
and $f \colon \alpha \to \beta$ increasing on $I$ or decreasing on $I$. Then $f$ is continuous on
$I$ if and only if the image $f(I)$ is order-connected.

Source: Lebl, Basic Analysis I, v6.3, Corollary 3.6.3, §3.6,
p. 150, states this for real-valued $f$ on an
interval $I \subseteq \mathbb{R}$ (with at least two points, in the book's convention) and $f$ not
constant, where $f(I)$ has at least two points, so that being order-connected means being an
interval in the book's sense; derived here without these assumptions and in this generality. -/
theorem continuousOn_iff_ordConnected_image_of_monotoneOn_or_antitoneOn {α β : Type*}
    [ConditionallyCompleteLinearOrder α] [DenselyOrdered α] [TopologicalSpace α] [OrderTopology α]
    [LinearOrder β] [DenselyOrdered β] [TopologicalSpace β] [OrderTopology β] {f : α → β}
    {I : Set α} (hI : I.OrdConnected) (hf : MonotoneOn f I ∨ AntitoneOn f I) :
    ContinuousOn f I ↔ (f '' I).OrdConnected := by
  refine ⟨fun hc => (hI.isPreconnected.image f hc).ordConnected, fun himg => ?_⟩
  rcases hf with hf | hf
  · exact hf.continuousOn_of_ordConnected_image himg
  · exact hf.continuousOn_of_ordConnected_image himg
